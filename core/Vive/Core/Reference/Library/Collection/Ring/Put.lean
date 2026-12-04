-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Ring.Visit

/-! The pending state records the wrapped bucket separately
    from its logical endpoints. Replacing the vacancy preserves
    occupancy and updates just that single resident. -/
namespace Vive.Core.Reference.Library.Collection

namespace Ring

namespace Visit
variable {k} (s : Visit k)
abbrev R := s.request.val
abbrev pos := s.R.pos s.query
abbrev low := s.R.lower s.query
abbrev high := s.R.upper s.query
abbrev bucket := s.R.bucket s.query
def hole := s.R.ring.remove s.pos
def closed := s.R.ring.changed s.pos s.value
theorem inside : s.pos<s.R.ring.len := s.R.inside s.request.property s.active
theorem bound : s.bucket<2^64 := Nat.lt_trans (s.R.valid.inside s.inside) s.R.valid.fits.1
theorem after_fit : s.low<2^64 ∧ s.high<2^64 := by
  have p := s.request.property
  have active := s.active
  have len : s.R.len<2^64 := s.R.valid.fits.2.2
  have l : s.R.lo<2^64 := s.R.first.toNat_lt
  have u : s.R.hi<2^64 := s.R.second.toNat_lt
  change s.R.active s.query at active
  change s.R.lower s.query<2^64 ∧ s.R.upper s.query<2^64
  cases eq : s.query
  · exact ⟨l,u⟩
  · rename_i v
    rw [eq] at active
    change s.R.lo<s.R.hi at active
    cases v <;> simp only [Request.lower,Request.upper] <;> omega
  · exact ⟨l,u⟩
def input := env s.R s.hole.cells s.low s.high s.bucket s.value
local notation "e" => s.input
private theorem source : Collection.value e Plan.row=s.hole.storage := by
  change Value.indexed (Store.count (s.R.ring.remove s.pos).cells) _=_
  rw [s.R.valid.removed s.inside];rfl
private theorem slot : index e Plan.ix=s.bucket := UInt64.toNat_ofNat_of_lt' s.bound
private theorem fill : Plan.edit.result e=Mutation.return_ s.closed.storage := by
  change Mutation.Edit.occupy.perform (Collection.value e Plan.row) (index e Plan.ix) s.value=_
  rw [source,slot]
  have vac : s.hole.cells[s.bucket]?=some none := s.R.valid.vacant s.inside
  have restored : s.hole.cells.set! s.bucket (some s.value)=s.closed.cells := Data.overwrite ..
  have count : s.hole.len+1=s.closed.len := by
    change s.R.ring.len-1+1=s.R.ring.len
    have := s.inside;omega
  simp only [Data.storage,Mutation.Edit.perform,vac,restored,count]
private theorem role (t : Term) :
    Collection.value e (Plan.wrap k t Plan.low Plan.high)=wrap s.query.kind (Collection.value e t) s.low s.high := by
  have a : index e Plan.low=s.low:=UInt64.toNat_ofNat_of_lt' s.after_fit.1
  have z : index e Plan.high=s.high:=UInt64.toNat_ofNat_of_lt' s.after_fit.2
  rw [wrapped,s.kind,a,z]
private theorem before : Collection.value e (Plan.wrap k (Plan.entry Plan.ring Plan.ix) Plan.low Plan.high)=s.R.hold s.query := by
  rw [role];simp [Plan.entry,Plan.ring,Plan.ring_,source];rfl
private theorem result : Collection.value e (Plan.wrap k (Plan.ring_ Plan.edit.revised) Plan.low Plan.high)=s.R.result s.query s.value := by
  have row : Collection.value e Plan.edit.revised=s.closed.storage := by change (Plan.edit.result e).table=_;rw [fill];rfl
  rw [role];simp [Plan.ring_,row];rfl
theorem filled : (Plan.put k).spec e=store k s := by
  have yes : Question.test e (.edit Plan.edit):= by change (Plan.edit.result e).ok=true;rw [fill];rfl
  simp only [Contract.spec,Contract.answer,Plan.put,success,Adapter.Diagram.eval,yes,↓reduceIte,interpret,List.map_cons,Option.map,before,result];rfl
end Visit
def put? (k) := Delegate.lift (store k) Visit.input Visit.filled
end Ring

end Vive.Core.Reference.Library.Collection
