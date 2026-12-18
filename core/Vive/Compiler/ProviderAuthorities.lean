-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProviderContract
import Vive.Compiler.Package.Dependencies
import Vive.Core.DeferredIndex
import Vive.Analysis.Reachable.Fold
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
  cleanup : List String
  grants : List String

private structure Node where
  key : String
  use : ProcInstance
  children : List String
  roles : List (String × Json) := []

/-- Carry type arguments where they select a native frame or a method.
    Public method bindings identify a capability without naming its implementation. -/
private def instances (edges : List (String × List String)) (methods : MethodTable) (site? : String → Option Site) (stored : Bool)
    (spell : String → String) (public? : String → Option String) : (String → String) × List Node := Id.run do
  let choices := (methods.index edges.length).read
  let typed := fun n => (site? n).any fun s =>
    stored && s.storageTypes?.isSome || s.methodSites?.isSome || s.worker.nativeLeaf.isSome && !s.worker.params.isEmpty ||
      s.children.any (fun k => (choices.lookup k).isSome || (public? k).isSome)
  unless edges.any (typed ·.1) do
    return (id,edges.map fun (n,cs) => ⟨n,⟨n,[]⟩,cs,[]⟩)
  let needed := Package.Dependencies.flags.analyze edges fun (n,cs) => ⟨n,cs,if typed n then 1 else 0⟩
  let calls := Std.HashMap.ofList edges
  let inspect := fun (i : ProcInstance) =>
    let s := site? i.name
    let args := ((s.bind (·.callTypes?)).getD []).toArray
    let children := calls.getD i.name []
    let params := s.elim [] (·.worker.params)
    let bindings := if i.types.isEmpty then params.zipIdx.map fun (p,j) => (p,Ty.var (toString j))
      else params.zip i.types
    let replaced := Std.HashMap.ofList ((s.bind (·.methodSites?)).getD [])
    let next := children.zipIdx.map fun (key,j) =>
      let previous := replaced[j]?
      let method := previous.isSome || (choices.lookup key).isSome
      let label? := s.bind fun _ => public? (previous.elim key Prod.fst)
      if !method && label?.isNone && needed.getD key 0 == 0 then (ProcInstance.mk key [],none) else
        let call := ProcInstance.ofCall key (args[j]?.getD []) bindings
        let target := ((choices.choice call ProcedureBindings.receiverTarget?).resolve call).toOption.getD call
        let target := if needed.getD target.name 0 == 0 then {target with types := []} else target
        let selection := previous.elim call fun (k,ts) => ProcInstance.ofCall k ts bindings
        let role? := label?.map fun label =>
          let types := selection.types.map fun t => Declarations.asJson toJson (Declarations.typeJsonAs spell t)
          Json.mkObj [("declaration",toJson label),("types",toJson types)]
        (target,role?)
    (i,next)
  let roots := edges.map fun (n,_) => ProcInstance.mk n []
  let reached := Analysis.Reachable.foldFromRoots roots inspect (fun row => .ok (row.2.map Prod.fst))
    (fun rows row => row :: rows) []
  let rows := (reached.map (·.value)).toOption.get!
  let ids := Std.HashMap.ofList (rows.zipIdx.map fun ((i,_),j) => (i,toString j))
  let key := fun i => ids.getD i ""
  let nodes := rows.map fun (i,cs) =>
    let roles := cs.filterMap fun (c,r) => r.map (key c,·)
    Node.mk (key i) i (cs.map (key ∘ Prod.fst)) roles
  return (fun n => key ⟨n,[]⟩,nodes)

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
  let select? := StorageProvider.required? records
  let (root,edges) := instances (aliases ++ edges) methods site? select?.isSome spell role?
  let sources := Std.HashMap.ofList <| edges.filterMap fun ⟨n,i,children,_⟩ => do
    let site ← site? i.name
    let d := if i.types.isEmpty then site.worker else applied site.worker i.types
    -- A method's type arguments apply to its declared frame. A routed
    -- implementation may take fewer arguments after binding a receiver.
    let host := host? layouts signature? origin spell d
    -- A closed caller can carry the union of several applications' hooks.
    -- Their typed sites also identify the operation or callback using each one.
    let selected : List (Core.Record × StorageProvider) := match site.storageTypes?,select? with
      | some types,some select =>
        let bindings := site.worker.params.zip i.types
        let locals := types.map fun (t : Ty) => t.subst bindings
        (select (d.args.map (·.ty) ++ locals)).toOption.get!
      | _,_ => []
    let keys := selected.map fun (r,s) => StorageProvider.key r.name s
    let storage := (site.storage ++ keys).filterMap (hooks.get[·]?)
    let cleanup := (selected.filterMap (·.2.callee?)).map root
    guard (host.isSome || !storage.isEmpty || !cleanup.isEmpty)
    let grants := d.providerGrants ++ storage.map Prod.fst
    -- The first selected edge delegates authority to the actual callback.
    return (n,Direct.mk host (d.callback.bind fun _ => children.head?) (storage.map Prod.snd) cleanup grants)
  let roles := Std.HashMap.ofList <| edges.filterMap fun e =>
    if e.roles.isEmpty then none else some (e.key,e.roles)
  let reach := Package.Dependencies.names.analyze edges fun e =>
    let direct := sources[e.key]?
    ⟨e.key,e.children ++ direct.elim [] (·.cleanup),if direct.isSome || roles.contains e.key then [e.key] else []⟩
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
      let mut labels := {}
      for key in reach.getD n [] do
        for (target,role) in roles.getD key [] do
          for (authority,_) in grants target do
            labels := Analysis.prependRow labels (authority,role)
      return Package.Promises.unique <| (grants n).map fun (authority,row) =>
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
