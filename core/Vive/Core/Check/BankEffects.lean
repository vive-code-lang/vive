-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects

/-! Byte windows can be disjoint while sharing one auxiliary bank. -/
namespace Vive.Core.BankEffects

abbrev Formal := ProcInstance × Nat
private abbrev Uses := Result (Array (Result (List Formal)))
abbrev Index := Std.HashMap String (CheckedProc × Thunk Uses)

/-- A move can import a saved stack from either formal, even a vacant one.
    Private locals start empty. A save, an observed allocation or a banked
    callee already demands the frame in which local moves exchange banks. -/
def needsBank (arity : Nat) (observe saves : Bool) : Op → Bool
  | .bank (.save ..) | .bank (.restore ..) => true
  | .bank .cleanup => saves
  | .alloc .. | .fromWords .. | .reserve .. => observe || saves
  | .move src dst => (observe || saves) && (src < arity || dst < arity)
  | _ => false

private def writes (arity : Nat) : Instr → List Nat
  | .step (.bank (.save i _)) .. | .step (.bank (.restore _ i)) .. => [i]
  | .step (.bank .cleanup) .. => List.range arity
  | .step (.move src dst) .. => [src,dst]
  | _ => []

/-- Index the first local write or the forwarded positions of each formal. -/
private def uses (proc : CheckedProc) : Uses := do
  let arity := proc.decl.args.length
  if proc.decl.isMethod then return Array.replicate arity (.error "The worker implementation is unresolved.")
  let mut rows := Array.replicate arity (.ok [] : Result (List Formal))
  if let some (.linked worker) := proc.decl.nativeLeaf then
    for i in worker.byteBankWrites do
      rows := rows.set! i (.error "The linked worker may change that bank.")
  for (ins,pc) in ← proc.reachable do
    for i in writes arity ins do
      if i < arity && rows[i]!.isOk then
        let line := proc.decl.body[pc]!
        rows := rows.set! i (.error s!"'{line.words.head!}' at {line.location} may change that bank.")
    if let .step (.call name types args _) .. := ins then
      for (i,j) in args.zipIdx do
        if i < arity then rows := rows.modify i (·.map ((⟨name,types⟩,j) :: ·))
  return rows

/-- Each body is indexed once on first demand, across all type tuples. -/
def index (procs : Std.HashMap String CheckedProc) : Index :=
  procs.map fun _ proc => (proc, Thunk.mk fun _ => uses proc)

/-- The requirements pass checks generic calls whose target or helpers
    can still select a different body. -/
def needsSelection (p : Checked) (caller : Proc) (types : List Ty) : Bool :=
  !types.isEmpty && !caller.params.isEmpty && !p.methods.isEmpty

def conditional (methods : MethodTable) (key : Formal) : Bool := Id.run do
  let (inst,_) := key
  let some choices := methods.lookup inst.name | return false
  if (choices.targets.lookup inst.types).isSome then return false
  return choices.mayOverride inst.types || (!choices.hasDefault &&
    (choices.receiverTarget? inst.types).isNone && (choices.familyTarget? inst.types).isNone)

/-- Select the implementation after substituting the caller's types. -/
private def forwarding (methods : MethodTable) (tables : Index) : Formal → Result (List Formal)
  | (call,i) => do
    let inst ← methods.select call
    let some (proc,table) := tables[inst.name]? | throw s!"unknown procedure '{inst.name}'"
    let rows ← table.get
    let children ← rows[i]!.mapError fun why => s!"'{inst.name}.{proc.decl.args[i]!.name}'. {why}"
    let bindings := proc.decl.params.zip inst.types
    return children.map fun (child,j) => (ProcInstance.ofCall child.name child.types bindings,j)

/-- Stop at previously checked formals or at choices awaiting substitution.
    Any definite write along the remaining paths still refuses the call. -/
def shared (methods : MethodTable) (tables : Index) (key : Formal) (stop : Formal → Bool) :
    Result (List Formal) :=
  Analysis.Reachable.reachableFromRoots [key] fun x =>
    if stop x then .ok [] else forwarding methods tables x

/-- Expand each demanded formal once. A write or unresolved target requires
    an exclusive bank at every caller position that forwards to it. -/
def byteBankWrites (p : Checked) (procs : Std.HashMap String CheckedProc) (banked : String → Bool) :
    Result (Std.HashMap String (List Nat)) := do
  let roots := p.procs.flatMap fun q =>
    if !banked q.decl.name then [] else q.decl.args.zipIdx.filterMap fun (s,i) =>
      if s.ty.isByteView then some (ProcInstance.mk q.decl.name (q.decl.params.map Ty.var),i) else none
  if roots.isEmpty then return {}
  let tables := index procs
  let mut pending := roots
  let mut seen : Std.HashSet Formal := {}
  let mut edges := []
  let mut seeds := []
  while !pending.isEmpty do
    let key := pending.head!
    pending := pending.tail!
    if seen.contains key then continue
    seen := seen.insert key
    if conditional p.methods key then
      seeds := key :: seeds
      continue
    match forwarding p.methods tables key with
    | .error _ => seeds := key :: seeds
    | .ok targets =>
      for t in targets do edges := (key,t) :: edges
      pending := targets ++ pending
  let affected := Std.HashSet.ofList (← dependents edges seeds)
  let mut masks := {}
  for key in roots.reverse do
    if affected.contains key then masks := masks.alter key.1.name fun a => some (key.2 :: a.getD [])
  return masks

end Vive.Core.BankEffects
