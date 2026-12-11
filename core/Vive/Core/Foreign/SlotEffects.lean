import Vive.Core.IR.Declarations
import Vive.Analysis.NameIndex

namespace Vive.Core.Foreign

/-- The C wrapper stages every vacant output and copies only values promised on
    the exit the provider actually takes. -/
def exitWrites (d : Proc) (staged : List (Slot × Nat)) (ok : Bool) :=
  Analysis.NameIndex.withMembers staged.length (if ok then d.yes else d.no) fun live =>
    staged.filter fun (s, _) => live s.name

theorem mem_exitWrites {d : Proc} {ok : Bool} {s : Slot} {i : Nat} :
    (s, i) ∈ exitWrites d (vacantParams d.args.zipIdx) ok ↔
    d.args[i]? = some s ∧ s.live = false ∧ s.name ∈ (if ok then d.yes else d.no) := by
  simp [exitWrites, Analysis.NameIndex.withMembers, vacantParams, List.mem_filter, List.mk_mem_zipIdx_iff_getElem?,
    and_assoc, and_left_comm, and_comm]

/-- A C provider can edit an explicitly lent live object. Mutable
    byte views already use a pointer and length. -/
def editsInput (d : Proc) (s : Slot) : Bool :=
  (d.nativeLeaf matches some (.external _) | some (.indirect _)) && (s.binding matches some (.edit _)) &&
    s.live && s.ty.byteCarrier != .mutbytes

/-- Ordinary scalar inputs cross by value. Occupancy on both exits determines
    whether the caller can rely on retaining an argument. -/
def retainedInput (d : Proc) (i : Nat) : Bool :=
  (d.nativeLeaf.isSome && (match d.nativeLeaf with
    | some (.linked w) => w.retained.contains i
    | some (.region .edit) => d.requiredReadOnly.contains i
    | _ => true)) &&
    (d.args[i]?).any fun s => !editsInput d s && s.live && s.ty.isScalar && d.liveOnExit true s && d.liveOnExit false s

end Vive.Core.Foreign
