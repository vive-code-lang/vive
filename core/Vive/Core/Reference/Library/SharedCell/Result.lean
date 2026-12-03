-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SharedCell.Operation

/-! Public and native values in the shared-cell client specification.
    The payload recovered on a successful receive comes from the
    response itself. The pre-call value is used on sends. -/
namespace Vive.Core.Reference.Library.SharedCell

open Provider

def Operation.args (op : Operation) (id : UInt64) (v : Value) : Slots :=
  match op with
  | .lock _ => #[some (handle id),none,none]
  | .unlock => #[some (guardValue id),some v,none]
  | .close | .retain => #[some (handle id),none]
  | .release => #[some (handle id)]

def Operation.raw (op : Operation) (id : UInt64) (v : Value) (ok : Bool) : Slots :=
  let received := if ok then some (full v) else none
  match op with
  | .lock wait => #[word id,word (flag wait),received]
  | .close => #[word id,received]
  | .unlock => #[word id,if ok then none else some (full v)]
  | .retain | .release => #[word id]

def Operation.outcome (op : Operation) (id : UInt64) (v : Value) (ok : Bool) : Machine.Stop :=
  let slots := match op with
    | .lock _ => if ok then #[none,some (guardValue id),some v] else op.args id v
    | .unlock => #[none,none,some (handle id)]
    | .close => if ok then #[none,some v] else op.args id v
    | .retain => #[some (handle id),some (handle id)]
    | .release => #[none]
  .returned (op.status ok) slots

def Operation.memory (op : Operation) (out : Effect) :=
  if op = .close ∧ out.ok then dispose out.mem else out.mem

def payload (fallback : Value) : Option Value → Value
  | some (.buffer _ xs) => xs.back?.getD fallback
  | _ => fallback

def Operation.receive (op : Operation) (item : Value) (out : Effect) :=
  if out.ok then match op with
    | .lock _ => payload item out.slots[2]!
    | .close => payload item out.slots[1]!
    | _ => item
  else item

theorem args_eq (x : Sample) (op : Operation) : (world x).slots op.inputs = op.args x.key x.item := by
  cases op <;> rfl

theorem raw_eq (x : Sample) (op : Operation) (ok : Bool) :
    (world x).slots (op.reply ok) = op.raw x.key x.item ok := by
  cases op <;> cases ok <;> rfl

theorem outcome_eq (x : Sample) (op : Operation) (ok : Bool) :
    op.spec.result (world x) ok = op.outcome x.key x.item ok := by
  cases op <;> cases ok <;> rfl

theorem memory_eq (x : Sample) (op : Operation) (out : Effect) (h : x.mem = out.mem) :
    (world x).memory (op.spec.after out.ok).final = op.memory out := by
  change (parameters x).memory (if op = .close ∧ out.ok then 1 else 0) = _
  unfold Operation.memory
  split <;> simp [parameters,h]

def Operation.attempt (op : Operation) (oracle : Oracle σ) (id : UInt64) (item : Value) :=
  Attempt oracle op.retry (.external op.symbol) (op.raw id item false)

/-- Control-flow and value transport require a retained key and mode.
    Every successfully received buffer contains one live payload. -/
def Operation.responds (op : Operation) (id : UInt64) (item : Value) (out : Effect) :=
  out.slots = op.raw id (op.receive item out) out.ok

def Operation.answers (op : Operation) (oracle : Oracle σ) (id : UInt64) (item : Value) :=
  ∀ m h out k, oracle (.external op.symbol) (op.raw id item false) m h out k → op.responds id item out

end Vive.Core.Reference.Library.SharedCell
