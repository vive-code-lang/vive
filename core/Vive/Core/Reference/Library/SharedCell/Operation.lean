-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SharedCell.Protocol
import Vive.Core.Reference.Library.SharedCell.Reader

/-! The public shared-cell operations and the exact raw calls their
    specializations issue. The blocking paths retry. Closing takes
    the element out and retires the single reserved buffer slot. -/
namespace Vive.Core.Reference.Library.SharedCell

def Operation.inputs : Operation → Cells
  | .lock _ => #[share,.vacant,.vacant]
  | .unlock => #[held,atom .item,.vacant]
  | .close | .retain => #[share,.vacant]
  | .release => #[share]

def Operation.reply (op : Operation) (ok : Bool) : Cells :=
  let received := if ok then atom .full else .vacant
  match op with
  | .lock wait => #[key,.word (.lit (flag wait)),received]
  | .close => #[key,received]
  | .unlock => #[key,if ok then .vacant else atom .full]
  | .retain | .release => #[key]

def Operation.outputs (op : Operation) (ok : Bool) : Cells :=
  match op with
  | .lock _ => if ok then #[.vacant,held,atom .item] else op.inputs
  | .unlock => #[.vacant,.vacant,share]
  | .close => if ok then #[.vacant,atom .item] else op.inputs
  | .retain => #[share,share]
  | .release => #[.vacant]

def Operation.spec (op : Operation) : Transfer.Spec Unit (Adapter.Payload Unit Content) where
  symbol := op.symbol
  inputs := op.inputs
  retry := op.retry
  request := op.reply false
  after ok := ⟨op.reply ok,op.status ok,op.outputs ok,if op = .close ∧ ok then 1 else 0⟩

abbrev Client (p : Checked) (q : CheckedProc) (op : Operation) := Transfer.Body world p q op.spec

def inspect? (p : Checked) (q : CheckedProc) (op : Operation) : Option (Client p q op) :=
  Transfer.inspect? (reader p) q op.spec

end Vive.Core.Reference.Library.SharedCell
