-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed
import Vive.Core.Dependents
import Vive.Core.IR.BodyFlow
import Vive.Core.Instantiation.Selection
import Vive.Core.TypeBindings

/-! View windows can be disjoint while sharing one auxiliary bank. -/
namespace Vive.Core.BankEffects

abbrev Formal := ProcInstance × Nat
abbrev Slots := Array (Result (List Formal))
abbrev Uses := Result Slots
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

def writes (arity : Nat) : Instr → List Nat
  | .step (.bank (.save i _)) .. | .step (.bank (.restore _ i)) .. => [i]
  | .step (.bank .cleanup) .. => List.range arity
  | .step (.move src dst) .. => [src,dst]
  | _ => []

def inherited (q : CheckedProc) :=
  match q.decl.nativeLeaf with
  | some (.linked w) => w.byteBankWrites
  | _ => []

def initial (arity : Nat) (imports : List Nat) : Slots :=
  imports.foldl (fun rows i => rows.set! i (.error "The linked worker may change that bank."))
    (Array.replicate arity (.ok []))

@[inline] def localWrite (body : Array Line) (arity pc : Nat) (rows : Slots) (i : Nat) : Slots :=
  if i < arity && rows[i]!.isOk then
    let line := body[pc]!
    rows.set! i (.error s!"'{line.words.head!}' at {line.location} may change that bank.")
  else rows

@[inline] def pass (arity : Nat) (to_ : ProcInstance) (rows : Slots) (arg : Nat × Nat) : Slots :=
  let (i,j) := arg
  if i < arity then rows.modify i (·.map ((to_,j) :: ·)) else rows

@[inline] def observe (body : Array Line) (arity : Nat) (rows : Slots) (site : Instr × Nat) : Slots :=
  let (ins,pc) := site
  let rows := (writes arity ins).foldl (localWrite body arity pc) rows
  match ins with
  | .step (.call name types args _) .. =>
    let target := ProcInstance.mk name types
    Analysis.Indexed.foldl args rows fun out pos arg => pass arity target out (arg,pos)
  | _ => rows

/-- Index the first local write or the forwarded positions of each formal. -/
def uses (proc : CheckedProc) : Uses := do
  let arity := proc.decl.args.length
  if proc.decl.isMethod then
    return Array.replicate arity (.error "The worker implementation is unresolved.")
  let rows := initial arity (inherited proc)
  proc.foldReachable rows fun out ins pc => observe proc.decl.body arity out (ins,pc)

/-- Each body is indexed once on first demand, across all type tuples. -/
def index (procs : Std.HashMap String CheckedProc) : Index :=
  procs.map fun _ proc => (proc, Thunk.mk fun _ => uses proc)

/-- The requirements pass checks generic calls whose target or helpers
    can still select a different body. -/
def needsSelection (p : Checked) (caller : Proc) (types : List Ty) : Bool :=
  !types.isEmpty && !caller.params.isEmpty && !p.methods.isEmpty

def conditional (methods : MethodTable) (tables : Index) (key : Formal) : Bool := Id.run do
  let (inst,_) := key
  -- A bare receiver can select another owner, even if the default has no overrides.
  let bare := fun (i : ProcInstance) =>
    i.types.head?.any (· matches .var _) && (tables[i.name]?).any (·.1.decl.policyDefault)
  if bare inst then return true
  let some choices := methods.lookup inst.name | return false
  return match choices.choose inst.types ProcedureBindings.receiverTarget? with
    | .exact _ => false
    | .missing => true
    | .original => choices.mayOverride inst.types
    | .forward worker =>
      choices.mayOverride inst.types || bare worker || (worker.fixedWorker? (methods.lookup worker.name)).isNone

/-- Select the implementation after substituting the caller's types. -/
def forwarding (methods : MethodTable) (tables : Index) : Formal → Result (List Formal)
  | (call,i) => do
    let inst ← methods.select call
    let some (proc,table) := tables[inst.name]? | throw s!"unknown procedure '{inst.name}'"
    let rows ← table.get
    let children ← rows[i]!.mapError fun why => s!"'{proc.decl.sourceName}.{proc.decl.args[i]!.name}'. {why}"
    let bindings := proc.decl.params.zip inst.types
    return children.map fun (child,j) => (child.subst bindings,j)

/-- Stop at previously checked formals or at choices awaiting substitution.
    Any definite write along the remaining paths still refuses the call. -/
def shared (methods : MethodTable) (tables : Index) (key : Formal) (stop : Formal → Bool) :
    Result (List Formal) :=
  Analysis.Reachable.reachableFromRoots [key] fun x =>
    if stop x then .ok [] else forwarding methods tables x

/-- Only a successful bank check can extend a caller's cache. -/
inductive Inspected (p : Checked) : Std.HashSet Formal → Prop where
  | empty : Inspected p {}
  | extend (known : Inspected p seen)
      (run : Analysis.Reachable.extendFromRoots [key] (forwarding p.methods (index p.proceduresByName)) seen = .ok more) :
      Inspected p more

def demand (p : Checked) (banked : String → Bool) :=
  p.procs.flatMap fun q =>
    if !banked q.decl.name then [] else Analysis.Indexed.filterMap q.decl.args fun i s =>
      if s.ty.isView then some (ProcInstance.mk q.decl.name (q.decl.params.map Ty.var),i) else none

/-- A missing forwarding row requires exclusive use of its bank. -/
def next? (methods : MethodTable) (tables : Index) (key : Formal) :=
  if conditional methods tables key then none else (forwarding methods tables key).toOption

structure UsesGraph where
  edges : List (Formal × Formal) := []
  conflicts : List Formal := []

def UsesGraph.add (g : UsesGraph) (row : Formal × Option (List Formal)) : UsesGraph :=
  match row.2 with
  | none => {g with conflicts := row.1 :: g.conflicts}
  | some children => {g with edges := children.foldl (fun es child => (row.1,child) :: es) g.edges}

/-- Expand each demanded formal once, then propagate conflicts back
    to callers at the positions from which the bank was passed. -/
def affected (roots : List Formal) (outgoing : Formal → Option (List Formal)) : Result (Std.HashSet Formal) := do
  let g ← Analysis.Reachable.foldFromRoots roots (fun k => (k,outgoing k)) (fun row => .ok (row.2.getD []))
    UsesGraph.add {}
  return Dependents.members g.value.edges g.value.conflicts

def masks (roots : List Formal) (selected : Std.HashSet Formal) : Std.HashMap String (List Nat) :=
  roots.foldr (fun k table =>
    if selected.contains k then table.alter k.1.name fun xs => some (k.2 :: xs.getD []) else table) {}

def byteBankWrites (p : Checked) (procs : Std.HashMap String CheckedProc) (banked : String → Bool) :
    Result (Std.HashMap String (List Nat)) := do
  let roots := demand p banked
  if roots.isEmpty then return {}
  let tables := index procs
  let positions ← affected roots (next? p.methods tables)
  return masks roots positions

end Vive.Core.BankEffects
