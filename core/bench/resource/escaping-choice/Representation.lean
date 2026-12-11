import Vive.Core.Reference.Primitive

namespace Vive.Core.EscapingChoice
open Reference

private def empty (capacity : Nat) : Value := .buffer capacity #[]
private def single (v : Value) : Value := .buffer 1 #[v]

theorem store_one (v : Value) :
    runOp policy #[some (empty 1), some v] mem (.put 0 1) =
      .ok ⟨true,#[some (single v),none],mem⟩ := by rfl

theorem denied_storage_preserves_item (v : Value) (mem : Memory) (policy : RunPolicy)
    (out : Effect) (step : runOp policy #[some v,none] mem (.init 1 (.lit 1)) = .ok out)
    (refused : out.ok = false) : out.slots = #[some v,none] := by
  simp only [runOp, readArg, bind, Except.bind, pure, Except.pure] at step
  split at step <;> cases step <;> simp_all

private def carrier (left : Bool) (v : Value) : Value :=
  if left then .record [single v, empty 0] else .record [empty 0, single v]

/-- Execute the real unpack, take and empty-release operations on a private
    carrier. The first take selects the successor exactly as in choose. -/
private def consume (policy : RunPolicy) (ch : Value) (mem : Memory) :
    Result (Bool × Bool × Bool × Slots × Memory) := do
  let fields ← runOp policy #[some ch,none,none,none,none] mem (.unpack 0 [1,2])
  let left ← runOp policy fields.slots fields.mem (.take 1 3)
  let value ← if left.ok then pure left else runOp policy left.slots left.mem (.take 2 4)
  let l ← runOp policy value.slots value.mem (.releaseEmpty 1)
  let r ← runOp policy l.slots l.mem (.releaseEmpty 2)
  return (left.ok,value.ok,l.ok && r.ok,r.slots,r.mem)

/-- Both alternatives discharge just the one unit of carrier capacity and
    retain the exact arbitrary payload in its corresponding output slot. -/
theorem consume_one (left : Bool) (v : Value) (mem : Memory) (prior : Nat) :
    consume policy (carrier left v) {mem with held := prior+1} =
      .ok (left,true,true,
        (if left then #[none,none,none,some v,none] else #[none,none,none,none,some v]),
        {mem with held := prior}) := by
  cases left <;>
    simp [consume, carrier, single, empty, runOp, readBuffer, liveAt,
      bind, Except.bind, pure, Except.pure]

end Vive.Core.EscapingChoice

#print axioms Vive.Core.EscapingChoice.store_one
#print axioms Vive.Core.EscapingChoice.denied_storage_preserves_item
#print axioms Vive.Core.EscapingChoice.consume_one
