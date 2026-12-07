import Vive.Core.WrittenSlots
import Vive.Core.Foreign.SlotEffects
import Vive.Core.SlotUse

namespace Vive.Core.ScalarInputs

/-- Storage constructors and shared reads write only their destination.
    A derived comparator receives both references and its result. -/
def written (ok : Bool) : Op → Option (List Nat)
  -- Dispatch chooses an edge. The worker calls account for their own writes.
  | .joinStart => some []
  -- Conservative on both edges; host reads can replace only this destination.
  | .host h => some h.destination.toList
  | .init dst _ | .sinit dst _ | .borrowCell dst .. | .borrow dst _ ⟨true,_⟩ | .openSlice dst .. => some [dst]
  | .relateRefs _ dst a b => some [a,b,dst]
  | op => Range.writtenSlots ok op

/-- The success footprint covers writes on either return edge. Unknown writes
    or passing the slot to another call prevent this certificate. -/
def untouched (i : Nat) (op : Op) := Range.preservesSlot i op

def keeps (i : Nat) : Instr → Bool
  | .step op .. => untouched i op
  | _ => true

def eligible (callee : CheckedProc) (i : Nat) : Bool :=
  if callee.decl.nativeLeaf.isSome then Foreign.retainedInput callee.decl i
  else if callee.decl.isMethod then
    -- Linking requires every interface implementation to submit these
    -- positions to the ordinary read-only check, including after substitution.
    (callee.decl.args[i]?).any (fun s => callee.decl.valueInputs.contains s.name ||
      (s.ty.isScalar && callee.decl.interfaceMember.isSome && callee.decl.requiredReadOnly.contains i))
  else (callee.decl.args[i]?).any (fun s => s.live && s.ty.isScalar)

def readOnly (callee : CheckedProc) (i : Nat) : Bool :=
  eligible callee i && callee.code.all (keeps i)

abbrev Formal := String × Nat

def primitiveKeeps (i : Nat) (op : Op) : Bool :=
  match written true op with
  | some changed => !changed.contains i
  | none => SlotUse.disjoint i op

/-- Follow one actual wherever it occurs, in formal order. Scanning many
    logical inputs should never rebuild the entire list of indexed pairs. -/
@[specialize] private def scan (i : Nat) (step : α → Nat → α) : List Nat → Nat → α → α
  | [], _, value => value
  | a :: args, j, value => scan i step args (j+1) (if a == i then step value j else value)

private def enqueueAt {α : Type} (args : List Nat) (i : Nat) (step : α → Nat → α) (todo : α) :=
  args.zipIdx.foldl (fun todo (a,j) => if a == i then step todo j else todo) todo

@[inline] private def enqueueFast {α : Type} (args : List Nat) (i : Nat) (step : α → Nat → α) (todo : α) :=
  scan i step args 0 todo

@[csimp] private theorem enqueue_eq : @enqueueAt = @enqueueFast := by
  funext α args i step todo
  suffices ∀ j, (args.zipIdx j).foldl (fun todo (a,k) => if a == i then step todo k else todo) todo =
      scan i step args j todo from this 0
  intro j
  induction args generalizing j todo with
  | nil => rfl
  | cons a rest ih => rw [List.zipIdx_cons,List.foldl_cons,scan,ih]

private def permittedAt (args : List Nat) (i : Nat) (allow : Nat → Bool) :=
  args.zipIdx.all (fun (a,j) => a != i || allow j)

@[inline] private def permittedFast (args : List Nat) (i : Nat) (allow : Nat → Bool) :=
  scan i (fun ok j => ok && allow j) args 0 true

@[csimp] private theorem permitted_eq : permittedAt = permittedFast := by
  funext args i allow
  suffices ∀ j ok, (ok && (args.zipIdx j).all (fun (a,k) => a != i || allow k)) =
      scan i (fun valid k => valid && allow k) args j ok from this 0 true
  intro j ok
  induction args generalizing j ok with
  | nil => simp [scan]
  | cons a rest ih =>
    rw [List.zipIdx_cons,List.all_cons,scan,← ih]
    by_cases h : a = i
    · simp [h,Bool.and_assoc]
    · simp [bne,h,beq_eq_false_iff_ne.mpr h]

def permits (formals : List Formal) (i : Nat) : Instr → Bool
  | .step (.call name _ args windows) .. => permittedAt args i fun j =>
      formals.contains (name,j) && !windows.any (·.position == j)
  | .step op .. => primitiveKeeps i op
  | _ => true

/-- Build graph-wide facts at most once, and only if forwarding needs them. -/
structure Forwarding (p : Checked) where
  find? : String → Option CheckedProc
  bound : Thunk Nat := Thunk.mk fun _ => p.procs.foldl (fun n proc => n + proc.decl.args.length) 0
  linked : Thunk Bool := Thunk.mk fun _ => p.procs.any (fun q => q.decl.nativeLeaf matches some (.linked _))

abbrev Forwarding.direct (p : Checked) : Forwarding p := { find? := p.findProc? }

def Forwarding.indexed (p : Checked)
    (procs := Thunk.mk fun _ => p.proceduresByName) : Forwarding p :=
  { find? := fun n => procs.get[n]? }

def validates (p : Checked) (formals : List Formal) (key : Formal)
    (ctx := Forwarding.direct p) : Bool :=
  (ctx.find? key.1).any fun proc =>
    eligible proc key.2 && proc.code.all (permits formals key.2)

/-- Explicit targets of a generic procedure that also has a default body. -/
def specializations (p : Checked) (name : String) : List (List Ty × String) :=
  match p.methods.lookup name with
  | some b => if b.hasDefault then b.targets else []
  | none => []

/-- Only visit parameters reached by forwarding this actual. Every queued
    parameter is distinct. The program's formal count bounds the search
    even for mutually recursive procedures. -/
def collect (p : Checked) (ctx : Forwarding p) : Nat → List Formal → List Formal → List Formal
  | 0, _, seen | _ + 1, [], seen => seen
  | fuel + 1, key :: todo, seen =>
    let seen := key :: seen
    let enqueue := fun (todo : List Formal) (child : Formal) =>
      if seen.contains child || todo.contains child then todo else child :: todo
    let todo := (specializations p key.1).foldl (fun rest entry => enqueue rest (entry.2,key.2)) todo
    let pending := (ctx.find? key.1).elim todo fun proc =>
      proc.code.foldl (init := todo) fun todo instr => match instr with
        | .step (.call name _ args _) .. =>
          enqueueAt args key.2 (fun todo j => enqueue todo (name,j)) todo
        | _ => todo
    collect p ctx fuel pending seen

def forwardingPlan (p : Checked) (key : Formal) (ctx := Forwarding.direct p) :=
  collect p ctx ctx.bound.get [key] []

def preserves (p : Checked) (callee : CheckedProc) (i : Nat)
    (ctx := Forwarding.direct p) : Bool :=
  ((specializations p callee.decl.name).isEmpty && readOnly callee i) || Id.run do
    let key := (callee.decl.name,i)
    let formals := forwardingPlan p key ctx
    return formals.contains key && formals.all (fun pair => validates p formals pair ctx)

end Vive.Core.ScalarInputs
