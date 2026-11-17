import Vive.Core.IR.Declarations

namespace Vive.Core.Foreign

/-- The C wrapper stages every vacant output and copies only values promised on
    the exit the provider actually takes. -/
def exitWrites (d : Proc) (staged : List (Slot × Nat)) (ok : Bool) :=
  staged.filter fun (s, _) => d.liveOnExit ok s

theorem mem_exitWrites {d : Proc} {ok : Bool} {s : Slot} {i : Nat} :
    (s, i) ∈ exitWrites d (vacantParams d.args.zipIdx) ok ↔
    d.args[i]? = some s ∧ s.live = false ∧ s.name ∈ (if ok then d.yes else d.no) := by
  simp [exitWrites, vacantParams, Proc.liveOnExit, List.mem_filter, List.mk_mem_zipIdx_iff_getElem?,
    and_assoc, and_left_comm, and_comm]

def inputCarrier (d : Proc) (ty : Ty) : Bool :=
  ty == .word || ((d.nativeLeaf matches some (.ambient _)) && (ty matches .fp _))

/-- Word-ABI providers retain their incoming words. Ambient operations also read
    their floating operands without ever writing through those formal slots. -/
def retainedInput (d : Proc) (i : Nat) : Bool :=
  (d.nativeLeaf.isSome && (match d.nativeLeaf with | some (.linked w) => w.retained.contains i | _ => true)) &&
    (d.args[i]?).any fun s => s.live && inputCarrier d s.ty && d.liveOnExit true s && d.liveOnExit false s

end Vive.Core.Foreign
