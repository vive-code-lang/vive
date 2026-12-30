-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProviderContract
import Vive.Compiler.Package.Dependencies
import Vive.Core.DeferredIndex
import Vive.Analysis.Reachable.Fold
import Vive.Analysis.Reachable.Indexed
import Vive.Core.Foreign.Grants
import Vive.Core.Instantiation.MethodIndex

namespace Vive.Compiler.ProviderContract
open Core Lean

structure Site where
  worker : Proc
  children : List String
  storage : List (String × Bool)
  callTypes? : Option (List (List Ty))
  methodSites? : Option (List (Nat × String × List Ty))
  storageTypes? : Option (List Ty)

private structure Direct where
  host? : Option Json
  callback? : Option String
  storage : List Json
  grants : List String

private structure Node where
  key : String
  use : ProcInstance
  children : List String
  roles : List (String × Json)
  storage : List (String × Bool)

/-- Carry type arguments where they select a native frame or a method.
    A public callee keeps its provider roles across private forwarding workers. -/
private def instances (edges : List (String × List String)) (methods : MethodTable) (site? : String → Option Site)
    (records : List Core.Record) (spell : String → String) (public? : String → Option String) : (String → String) × List Node := Id.run do
  let select? := StorageProvider.required? records
  let choices := (methods.index edges.length).read
  -- Keep arguments only on paths with both a typed operation (1) and
  -- a possible provider (2). Dispatch and resident selection can add both.
  let demand := fun (n,cs) =>
    if !methods.isEmpty && cs.any (fun k => (choices.lookup k).isSome) then 3 else
    (site? n).elim 0 fun s =>
      let native := s.worker.nativeLeaf.isSome
      if select?.isSome && s.storageTypes?.isSome || s.methodSites?.isSome || native && !s.worker.params.isEmpty then 3 else
      (if native || !s.storage.isEmpty then 2 else 0) + (if cs.any (fun k => (public? k).isSome) then 1 else 0)
  unless edges.any (fun e => (demand e).testBit 0) do
    return (id,edges.map fun (n,cs) => ⟨n,⟨n,[]⟩,cs,[],[]⟩)
  let needed := Package.Dependencies.flags.analyze edges fun e => ⟨e.1,e.2,demand e⟩
  let calls := Std.HashMap.ofList edges
  let inspect := fun (i : ProcInstance) =>
    let s := site? i.name
    let args := ((s.bind (·.callTypes?)).getD []).toArray
    let children := calls.getD i.name []
    let params := s.elim [] (·.worker.params)
    let bindings := if i.types.isEmpty then params.zipIdx.map fun (p,j) => (p,Ty.var (toString j))
      else params.zip i.types
    -- Apply fixed stored operands even inside an open worker. A disposer
    -- contributes its public role just like an explicit call.
    let selected : List (Core.Record × StorageProvider) := match s,select? with
      | some {worker,storageTypes? := some locals,..},some select =>
        let types := worker.args.map (·.ty) ++ locals
        (select (types.map (·.subst bindings))).toOption.get!
      | _,_ => []
    let children := if selected.isEmpty then children else children ++ selected.filterMap (·.2.callee?)
    let replaced := Std.HashMap.ofList ((s.bind (·.methodSites?)).getD [])
    let next := children.zipIdx.map fun (key,j) =>
      let previous := replaced[j]?
      let method := previous.isSome || (choices.lookup key).isSome
      let label? := s.bind fun _ => public? (previous.elim key Prod.fst)
      let need := needed.getD key 0
      if !method && (need < 2 || need == 2 && label?.isNone) then (ProcInstance.mk key [],[]) else
        let call := ProcInstance.ofCall key (args[j]?.getD []) bindings
        let step := choices.step call ProcedureBindings.receiverTarget?
        let target := ((step.enter choices.target?).resolve call).toOption.getD call
        let target := if needed.getD target.name 0 == 3 then target else {target with types := []}
        let selection := previous.elim call fun (k,ts) => ProcInstance.ofCall k ts bindings
        let role := fun (i : ProcInstance) (label : String) =>
          let types := i.types.map fun t => Declarations.asJson toJson (Declarations.typeJsonAs spell t)
          Json.mkObj [("declaration",toJson label),("types",toJson types)]
        let roles := (label?.map (role selection)).toList
        -- A wildcard or family also calls its worker at the forwarded types.
        let chosen := if previous.isNone then step else choices.step selection ProcedureBindings.receiverTarget?
        match chosen with
        | .forward worker => (target, (public? worker.name).elim roles fun label => role worker label :: roles)
        | _ => (target,roles)
    (i,next,selected.map fun (r,p) => StorageProvider.key r.name p)
  let roots := edges.map fun (n,_) => ProcInstance.mk n []
  let reached := Analysis.Reachable.foldFromRoots roots inspect (fun row => .ok (row.2.1.map Prod.fst))
    (fun rows row => row :: rows) []
  let rows := (reached.map (·.value)).toOption.get!
  let ids := Std.HashMap.ofList (rows.zipIdx.map fun ((i,_),j) => (i,toString j))
  let key := fun i => ids.getD i ""
  let nodes := rows.map fun (i,cs,keys) =>
    let roles := cs.flatMap fun (c,rs) => rs.map (key c,·)
    Node.mk (key i) i (cs.map (key ∘ Prod.fst)) roles keys
  return (fun n => key ⟨n,[]⟩,nodes)

/-- Propagate provider keys, not every operation on every path to them.
    A single provider can serve many permutations of a recursive call. -/
@[inline] def providers (nodes : List a) (name : a -> String) (children : a -> List String)
    (direct : String -> Bool) :=
  Package.Dependencies.names.analyze nodes fun e =>
    ⟨name e, children e, if direct (name e) then [name e] else []⟩

abbrev Links := Std.HashMap String (List String)

/-- Repeated declarations contribute all their outgoing edges. -/
@[inline] def outgoing (nodes : List a) (name : a -> String) (children : a -> List String) : Links :=
  nodes.foldl (init := {}) fun acc e =>
    acc.alter (name e) fun old => some ((children e).reverseAux (old.getD []))

/-- Collect the public operations of one requested entry. The provider
    index excludes cycles that cannot reach any authority. -/
def paths (links reach : Links) (direct role : String -> Bool) (entry : String) :=
  (Analysis.Reachable.visit links {} [entry]).toList.filter fun key =>
    (direct key || role key) && !(reach.getD key []).isEmpty

structure Report where
  rows : String → Json
  trust : String → List String

/-- Follow checked calls, including concrete dispatch redirects and stored
    disposers. Reachability uses worker keys. Only provider facts leave the graph. -/
def authorities (records : List Record) (sites : List Site)
    (adapters : List (String × String)) (methods : MethodTable) (origin spell : String → String)
    (role? : String → Option String) : Report :=
  let layouts := deferredIndex fun _ => Record.byName records
  let hooks := deferredIndex fun _ => Std.HashMap.ofList <| records.flatMap fun r =>
    (StorageProvider.ofRecord r).filterMap fun s =>
      (storage? origin spell r s).map fun row => (StorageProvider.key r.name s,r.origin,row)
  let workers := Std.HashMap.ofList (sites.map fun s => (s.worker.name,s))
  let adapted := Std.HashSet.ofList (adapters.map Prod.fst)
  let site? := fun n => workers[n]?
  let signature? := fun n => workers[n]?.map Site.worker
  let edges := sites.filterMap fun s =>
    let n := s.worker.name
    if adapted.contains n then none else some (n,s.children)
  let aliases := adapters.map fun (name,worker) => (name,[worker])
  let (root,edges) := instances (aliases ++ edges) methods site? records spell role?
  let sources := Std.HashMap.ofList <| edges.filterMap fun ⟨n,i,children,_,keys⟩ => do
    let site ← site? i.name
    let d := if i.types.isEmpty then site.worker else applied site.worker i.types
    -- A method's type arguments apply to its declared frame. A routed
    -- implementation may take fewer arguments after binding a receiver.
    let host := host? layouts signature? origin spell d
    let storage := (site.storage ++ keys).filterMap (hooks.get[·]?)
    guard (host.isSome || !storage.isEmpty)
    let grants := d.providerGrants ++ storage.map Prod.fst
    -- The first selected edge delegates authority to the actual callback.
    return (n,Direct.mk host (d.callback.bind fun _ => children.head?) (storage.map Prod.snd) grants)
  let roles := Std.HashMap.ofList <| edges.filterMap fun e =>
    if e.roles.isEmpty then none else some (e.key,e.roles)
  let reach := providers edges Node.key Node.children sources.contains
  let links := deferredIndex fun _ => outgoing edges Node.key Node.children
  let collect := fun (start : String → String) (host : Direct → Option Json) => Id.run do
    let rows := sources.map fun _ s => (host s).toList ++ s.storage
    if roles.isEmpty then
      return Thunk.pure fun n => Package.Promises.unique ((reach.getD (start n) []).flatMap (rows.getD · []))
    -- Different private paths can confer the same authority. Key each row once
    -- and share the distinct grants reached by each public operation.
    let named := rows.map fun _ xs => xs.map fun j => (j.compress,j)
    let facts := reach.map fun _ keys =>
      deferredIndex fun _ => (Std.HashMap.ofList (keys.flatMap (named.getD · []))).toList
    let grants := fun key => (facts[key]?).elim [] (·.get)
    -- Box the lookup so Lean keeps the graph outside the per-worker query.
    return Thunk.pure fun name => Id.run do
      let n := start name
      let offered := grants n
      if offered.isEmpty then return .arr #[]
      let mut labels := {}
      for key in paths links.get reach sources.contains roles.contains n do
        for (target,role) in roles.getD key [] do
          for (authority,_) in grants target do
            labels := Analysis.prependRow labels (authority,role)
      return Package.Promises.unique <| offered.map fun (authority,row) =>
        (labels[authority]?).elim row fun rs => row.setObjVal! "operations" (Package.Promises.unique rs)
  -- A flat delegated set stays finite if a callback reaches its own driver.
  let plain := deferredIndex fun _ => collect id Direct.host?
  let rows := collect root fun s => s.host?.map fun row =>
    s.callback?.elim row fun cb => row.setObjVal! "callbackProviders" (plain.get.get cb)
  let trust := fun name =>
    let reached := (reach.getD (root name) []).flatMap fun k => (sources[k]?).elim [] (·.grants)
    reached.mergeSort.eraseReps
  ⟨rows.get, trust⟩

end Vive.Compiler.ProviderContract
