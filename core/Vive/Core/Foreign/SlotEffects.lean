import Vive.Core.IR.Declarations
import Vive.Analysis.Membership

namespace Vive.Core.Foreign

/-- The C wrapper stages every vacant output and copies only values promised on
    the exit the provider actually takes. -/
def exitWrites (d : Proc) (staged : List (Slot × Nat)) (ok : Bool) :=
  Analysis.withMembers staged.length (if ok then d.yes else d.no) fun live =>
    staged.filter fun (s, _) => live s.name

theorem mem_exitWrites {d : Proc} {ok : Bool} {s : Slot} {i : Nat} :
    (s, i) ∈ exitWrites d (vacantParams d.args.zipIdx) ok ↔
    d.args[i]? = some s ∧ s.live = false ∧ s.name ∈ (if ok then d.yes else d.no) := by
  simp [exitWrites, Analysis.withMembers, vacantParams, List.mem_filter, List.mk_mem_zipIdx_iff_getElem?,
    and_assoc, and_left_comm, and_comm]

/-- A C provider can edit an explicitly lent live object. Mutable
    byte views already use a pointer and length. -/
def editsInput (d : Proc) (s : Slot) : Bool :=
  (d.nativeLeaf matches some (.external _) | some (.indirect _)) && (s.binding matches some (.edit _)) &&
    s.live && s.ty.byteCarrier != .mutbytes

/-- A linked worker publishes its retained positions. A scoped edit
    preserves scalar inputs only where the driver requires read access. -/
@[inline] def inputSubset? (d : Proc) : Option (List Nat) :=
  match d.nativeLeaf with
  | some (.linked w) => some w.retained
  | some (.region .edit) => some d.requiredReadOnly
  | _ => none

/-- Ordinary scalar inputs cross by value. Occupancy on both exits determines
    whether the caller can rely on retaining an argument. -/
def retainedInput (d : Proc) (i : Nat) : Bool :=
  (d.nativeLeaf.isSome && (inputSubset? d).all (·.contains i)) &&
    (d.args[i]?).any fun s => !editsInput d s && s.live && s.ty.isScalar && d.liveOnExit true s && d.liveOnExit false s

/-- For a linked worker or scoped edit only supplied positions need an exit
    lookup. All other native roles can consider every live formal. -/
@[inline] def withRetainedInputs (d : Proc) (slots : Array Slot) (read : (Nat → Bool) → α) : α :=
  let positions := inputSubset? d
  let width := match positions with
    | some ids => ids.length
    | none => slots.countP (·.live)
  Analysis.withMembers width (positions.getD []) fun allowed =>
  Analysis.withMembers width d.yes fun yes =>
  Analysis.withMembers width d.no fun no =>
    read fun i => (d.nativeLeaf.isSome && (positions.isNone || allowed i)) &&
      slots[i]?.any fun s => !editsInput d s && s.live && s.ty.isScalar && yes s.name && no s.name

theorem withRetainedInputs_eq (d : Proc) (read : (Nat → Bool) → α) :
    withRetainedInputs d d.args.toArray read = read (retainedInput d) := by
  simp only [withRetainedInputs,Analysis.withMembers]
  apply congrArg read
  funext i
  simp only [retainedInput, List.getElem?_toArray, Proc.liveOnExit]
  cases inputSubset? d <;> simp

end Vive.Core.Foreign
