-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Array
import Vive.Core.Native.BoundWorkerPlan
import Vive.Core.Native.CallOperands
import Vive.Core.Native.WorkerPrototype

/-! Package-local execution entries reuse the host binder's frame layout.
    Each repeated caller builds one immutable frame in its own activation.
    The existing symbol can call the same body with a fresh frame. -/
namespace Vive.Core.Native.BoundWorker

def Source.expression (s : Source) (e : Emitter) :=
  if s.value then e.place s.slot else "&" ++ e.place s.slot

/-- Shared types can be dereferenced in place. A unit-local type crosses
    the link as an opaque pointer and regains its type in the provider. -/
private def frame (e : Emitter) (worker : LinkedWorker) (saved : Positions) :
    HostABI.BoundFrame × Std.HashSet Nat := Id.run do
  let raw := directWorker worker e.layout e.proc.decl.args e.valueInputs false "f"
  let slots := e.proc.decl.args.toArray
  let retained := Std.HashSet.ofList worker.retained
  let mut params := raw.parameters.toArray
  let mut typed := {}
  let mut names : Std.HashSet String := {}
  for i in saved do
    let s := slots[i]!
    let name := s!"f{i}"
    names := names.insert name
    if rawValue (retained.contains i) s then continue
    let ty := e.layout.sharedType? s.ty
    params := params.set! i (.pointer (ty.getD "void" ++ " *") name)
    if ty.isSome then typed := typed.insert i
  let abi := HostABI.BoundFrame.ofParams ("args_" ++ worker.symbol) params.toList (fun _ => "")
    (bind := fun p => names.contains p.field)
  return (abi,typed)

private def operands (e : Emitter) (worker : LinkedWorker) (saved : Std.HashSet Nat) :=
  let name := fun i => (if saved.contains i then e.frameName ++ "->" else "") ++ s!"f{i}"
  (directWorker worker e.layout e.proc.decl.args e.valueInputs false "f" name).operands

def invoke (e : Emitter) (worker : LinkedWorker) (proto : String) (saved : Positions) (fresh := false) : String :=
  let (f,_) := frame e worker saved
  let actuals := (directWorker worker e.layout e.proc.decl.args e.valueInputs true).operands
  let index := Std.HashSet.ofList saved
  let (bound,remaining) := actuals.zipIdx.partition fun (_,i) => index.contains i
  let (init,src) := if fresh then ([f.stackValue "bound" (bound.map Prod.fst)],"&bound") else ([],"bound")
  String.intercalate "\n" ((proto ++ " {") :: init ++ [f.invoke src (remaining.map Prod.fst)])

private def plain (w : WorkerPlan) :=
  !w.banked && !w.frames.privateBanks.contains w.proc.decl.name && !Parallel.hasGate w.proc &&
    w.bodies.all (·.variant == .ordinary) && w.debugInfo.isNone

def Caller.rendered (e : Emitter) (edit? : Option ResidentCall) : Caller :=
  let stable := fun i => !e.fieldHomes.contains i && !e.staged.val.contains i && (e.sharedInput? i).isNone
  {proc := e.proc, values := e.supplied.val, edit?, stable, accepts := e.ordinaryCall,
   views := e.callViews, loops := Thunk.pure e.loops.info}

private abbrev Entries := List (WorkerPlan × String)

structure Selection where
  entries : Entries
  declarations : List String := []
  wrappers : List String := []

/-- One activation can reuse the same ordered fields for the same linked worker. -/
private structure FrameKey where
  caller : String
  symbol : String
  fields : List Source
  deriving Ord

private def consumers (plan : Selection) (direct : String → Bool) (layouts : Frames) : Selection := Id.run do
  let entries := plan.entries
  let some (first,_) := entries.head? | return plan
  let targets := entries.filterMap fun (w,_) => do
    let some (.linked link) := w.proc.decl.nativeLeaf | none
    guard (direct w.proc.decl.name && eligible link.toLinkedWorker w.argumentCount)
    let saved ← layouts[link.symbol]?
    let (abi,_) := frame w.toEmitter link.toLinkedWorker saved
    return (w.proc.decl.name,(link.toLinkedWorker,abi))
  if targets.isEmpty then return plan
  let lookup := Std.HashMap.ofList targets
  let edits := Std.HashMap.ofList first.graph.residentEdits
  let ws := Std.HashMap.ofList (entries.map fun (w,_) => (w.proc.decl.name,w.toEmitter))
  let callers := entries.filterMap fun (w,_) =>
    if plain w then some (Caller.rendered w.toEmitter edits[w.proc.decl.name]?) else none
  let mut prepared : Std.HashMap String BoundCalls := {}
  let mut variants : Std.HashMap String BoundCalls := {}
  let mut declarations : Std.HashMap String String := {}
  let mut names : Std.TreeMap FrameKey String := {}
  for site in sites callers (fun n => (lookup[n]?).map Prod.fst) do
    let worker := site.route.worker
    let saved := layouts[worker.symbol]!
    let some fields := site.route.fields.choose? saved | continue
    let some caller := ws[site.caller]? | continue
    let target := site.route.first.proc.decl.name
    let some (_,abi) := lookup[target]? | continue
    let key : FrameKey := ⟨site.caller,worker.symbol,fields⟩
    let seen := names[key]?
    let id := seen.getD s!"frame{site.pc}"
    let mut entry := prepared.getD site.caller caller.bound
    if seen.isNone then
      names := names.insert key id
      let values := fields.map (·.expression caller)
      entry := {entry with locals := abi.stackValue id values :: entry.locals}
    prepared := prepared.insert site.caller {entry with atCall := entry.atCall.insert site.pc ("&" ++ id)}
    for (name,next?) in site.route.via do
      let atCall := next?.elim {} fun pc => ({} : Std.HashMap Nat String).insert pc "bound"
      variants := variants.insert name {forwarding? := some abi.tag, atCall, fixed := saved}
    if !declarations.contains target then declarations := declarations.insert target abi.localDecl
  let mut result := #[]
  for (w,sig) in entries do
    let name := w.proc.decl.name
    result := result.push ({w with bound := prepared.getD name w.bound},sig)
    if let some bound := variants[name]? then
      let extra := {w with bound}
      result := result.push (extra,extra.prototype)
  return {plan with entries := result.toList, declarations := declarations.toList.map Prod.snd ++ plan.declarations}

private def standalone (root : WorkerPlan) := plain root && root.proc.decl.nativeLeaf.isNone &&
  (root.graph.residentEdits.lookup root.proc.decl.name).isNone && !Analysis.Indexed.anyArray root.proc.code (fun pc _ =>
    root.frames.tails[(root.proc.decl.name,pc)]? matches some .sameABI)

private def produce (root : WorkerPlan) (sig : String) (w : LinkedWorker)
    (saved : Positions) (result : Selection) : Selection := Id.run do
  let e := root.toEmitter
  let (abi,typed) := frame e w saved
  let decls := abi.localDecl :: result.declarations
  let proto := HostABI.specialize (abi.executeAs e.frameName)
  let index := Std.HashSet.ofList saved
  let params := operands e w index
  if !standalone root then
    let call := e.toModule.symbol e.proc.decl.name ++ "(" ++ String.intercalate ", " params ++ ")"
    return { entries := (root,sig) :: result.entries
             declarations := decls
             wrappers := (proto ++ " {\n  return " ++ call ++ ";\n}") :: result.wrappers}
  -- Read addresses from the immutable frame where they are used. Eager
  -- loads at entry keep many pointers live across a short dispatch path.
  let mut parameters := #[]
  let mut addresses : Std.HashSet Nat := {}
  for ((p,value),i) in (e.parameters.zip params).zipIdx do
    if typed.contains i && !e.supplied.val.contains i then
      addresses := addresses.insert i
    else parameters := parameters.push s!"  {p} = {value};"
  let body := {root with bound := {e.bound with parameters := parameters.toList, addresses}}
  return { entries := (body,proto) :: result.entries
           declarations := (sig ++ ";") :: decls
           wrappers := invoke e w sig saved true :: result.wrappers }

/-- Each opened worker keeps its own prepared frame and ordinary route. -/
def select (entries : Entries) (direct : String → Bool) (providers : List LinkedWorker)
    (layouts : Frames) : Selection := Id.run do
  if layouts.isEmpty then return {entries}
  let selected := Std.HashMap.ofList <| providers.filterMap fun w =>
    layouts[w.symbol]?.map fun saved => (w.symbol,(w,saved))
  let plan := if selected.isEmpty then {entries} else
    entries.foldr (fun (root,sig) result =>
      match selected[root.proc.decl.name]? with
      | none => {result with entries := (root,sig) :: result.entries}
      | some (w,saved) => produce root sig w saved result) {entries := []}
  return consumers plan direct layouts

end Vive.Core.Native.BoundWorker
