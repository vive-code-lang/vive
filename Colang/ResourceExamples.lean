import Colang.Resource

namespace Colang.Resource.Examples

/-- Move a transaction into its caller's slot. Success requires finish there.
    An error in the caller aborts the transferred transaction. -/
def transfer : Program :=
  .scope none (.seq
    (.scope (some .mustFinish) (.act (.move 0 1)))
    (.branch (.act (.finish 0)) .fail))

private def observe (p : Program) (oracle : Oracle) : Option (ExitKind × Nat × List Receipt) :=
  (run p {} oracle).map fun (k, t) => (k, t.nextId, t.receipts)

example : accepts transfer = true := rfl
example : observe transfer (fun _ => .left) = some (.normal, 1, [⟨0, .finish⟩]) := rfl
example : observe transfer (fun _ => .right) = some (.failure, 1, [⟨0, .abort⟩]) := rfl

/-- The same obligation is discharged once on either side of the atomic move. -/
private def cancelAt (node : Nat) : Oracle := fun n => if n = node then .interrupt else .left

example : observe transfer (cancelAt 8) = some (.cancel, 1, [⟨0, .abort⟩]) := rfl
example : observe transfer (cancelAt 5) = some (.cancel, 1, [⟨0, .abort⟩]) := rfl

/-- Both resources have automatic cleanup, but raw assignment destroys the
    outer binding before its scope can dispose it. The machine returns only
    the inner resource's receipt. -/
def overwrite : Program :=
  .scope (some .auto) (.scope (some .auto) (.act (.move 0 1)))

example : accepts overwrite = false := rfl
example : observe overwrite (fun _ => .left) = some (.normal, 2, [⟨1, .dispose⟩]) := rfl

/-- An uncommitted success cannot be hidden on a branch the test run missed. -/
def missingFinish : Program :=
  .scope (some .mustFinish) (.branch (.act (.finish 0)) .skip)

example : accepts missingFinish = false := rfl
example : observe missingFinish (fun _ => .left) = some (.normal, 1, [⟨0, .finish⟩]) := rfl
example : observe missingFinish (fun _ => .right) = none := rfl

end Colang.Resource.Examples
