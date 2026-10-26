import Vive.Link
import Vive.ProtocolLibrary

namespace Vive.ProtocolProbe

open Language

/-- No phase reached by the first instance can authorize an operation that
    the second instance refuses, for any two linked rule families. -/
theorem right_refusal {left : Rules T A C} {right : Rules U B K}
    (denied : right.prim op u = none)
    (p : Program (T × U) (Sum A B) (C × K)) (f : Proc (T × U) (Sum A B) (C × K)) :
    checkBlock (Link.rules left right) p f (t, u) (.prim (.inr op) yes no) = false := by
  simp [checkBlock, Link.rules, denied]

private abbrev Two := Proc (ProtocolLibrary.Ty × ProtocolLibrary.Ty)
  (Sum ProtocolLibrary.Op ProtocolLibrary.Op) (Unit × Unit)

/-- Submit the first instance. A lost acknowledgement returns that instance
    as uncertain. Acknowledgement permits finishing only the submitted one. -/
private def submitFirst (finish : Sum ProtocolLibrary.Op ProtocolLibrary.Op)
    (success : ProtocolLibrary.Ty × ProtocolLibrary.Ty) : Two :=
  let start := (ProtocolLibrary.Ty.live .fresh, ProtocolLibrary.Ty.live .fresh)
  let acknowledged := (ProtocolLibrary.Ty.live .committed, ProtocolLibrary.Ty.live .fresh)
  let uncertain := (ProtocolLibrary.Ty.live .uncertain, ProtocolLibrary.Ty.live .fresh)
  ⟨start, (success, uncertain),
    [(start, .prim (.inl (.invoke .submit)) 1 2),
     (acknowledged, .prim finish 3 2), (uncertain, .ret false), (success, .ret true)]⟩

private def correct := submitFirst (.inl (.finish .applied)) (.settled, .live .fresh)
private def switched := submitFirst (.inr (.finish .applied)) (.live .committed, .settled)

example : check (Link.rules ProtocolLibrary.rules ProtocolLibrary.rules) [correct] = true := rfl
example : check (Link.rules ProtocolLibrary.rules ProtocolLibrary.rules) [switched] = false := rfl

private def receiptsAfterAck (f : Two) (a b : Nat) : Option (List Nat × List Nat) := do
  let ack : ProtocolLibrary.Event := { network := some ⟨true, true⟩ }
  let turn : Turn (ProtocolLibrary.Event × ProtocolLibrary.Event) := ⟨[], true, ack, {}⟩
  let (machine, world) ← run (Link.runtime ProtocolLibrary.runtime ProtocolLibrary.runtime)
    (erase [f]) (.active 0 0 (some a, some b)) ({}, {}) [turn, turn, turn]
  let (true, _) ← machine.result? | none
  return (world.1.receipts.map (·.id), world.2.receipts.map (·.id))

/-- Running the rejected program unchecked actually records a receipt for the
    untouched instance. The two programs differ at the choice of receiver. -/
example (a b : Nat) : receiptsAfterAck correct a b = some ([a], []) := rfl
example (a b : Nat) : receiptsAfterAck switched a b = some ([], [b]) := rfl

end Vive.ProtocolProbe
