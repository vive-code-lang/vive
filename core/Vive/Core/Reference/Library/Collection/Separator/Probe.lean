-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Separator.Fields

/-! A pending predicate question lends the next resident
    from the requested end. A positive answer fixes the
    boundary at the delimiter's original index. -/
namespace Vive.Core.Reference.Library.Collection

namespace Separator

namespace Scan
variable (s : Scan)
local notation "r" => s.env
theorem pos_ : index r Plan.pos=s.pos := Fields.pos s.valid.2
theorem index_ (h : s.live) : index r (Plan.target s.back)=s.pending := by
  unfold Plan.target pending
  cases e : s.back
  · exact s.pos_
  · have nz : s.pos≠s.bounds.low := by intro v;apply h;right;right;simpa [Bounds.bound,e] using v
    have ge := s.valid.1
    change index r (Plan.pos-1)=_
    rw [Laws.sub _ (by rw [Laws.atOne,pos_];omega),pos_,Laws.atOne]
    rfl
theorem fetched (h : s.live) : Sequence.view.get r (index r (Plan.target s.back))=some (s.probe h).item := by
  rw [index_ s h]
  have inside : s.pending<s.bounds.source.data.size := Nat.lt_of_lt_of_le (s.probe h).valid.2 s.bounds.valid.2
  change s.bounds.source.data[s.pending]?=some ((s.bounds.source.data[s.pending]?).getD default)
  rw [getElem?_pos s.bounds.source.data s.pending inside];rfl
theorem loaded (h : s.live) :
    value r (Sequence.loan Sequence.view (Plan.target s.back))=Value.reference (s.probe h).item := by
  change Value.reference ((Sequence.view.get r _).getD default)=_;rw [s.fetched h];rfl
theorem referred (h : s.live) : value r (Plan.probe (Plan.target s.back))=(s.probe h).role := by
  have x : evaluate r (Plan.target s.back)=s.pending.toUInt64 := by rw [←s.index_ h];simp [index]
  simp only [Plan.probe,Iterator.tuple_value,List.map_cons,List.map_nil,Laws.evalBits,x];rfl
private theorem chosen : Plan.ask.answer r=(if s.live then Plan.lent s.back else Plan.bad).eval (Question.test r) := by
  unfold Plan.ask Contract.answer Scan.env
  rw [Fields.matched]
  by_cases a : s.hit
  · have z : ¬s.live:=fun h=>h (.inl a)
    rw [if_pos a,if_neg z]
  · rw [if_neg a,Fields.last]
    by_cases b : s.bounds.last
    · have z : ¬s.live:=fun h=>h (.inr (.inl b))
      rw [if_pos b,if_neg z]
    · rw [if_neg b,Fields.dir,Fields.done_ s.valid.2]
      by_cases c : s.pos=s.bounds.bound s.back
      · have z : ¬s.live:=fun h=>h (.inr (.inr c))
        rw [if_pos c,if_neg z]
      · have z : s.live:=fun h=>by rcases h with x|x|x <;> contradiction
        rw [if_neg c,if_pos z]
        change (if (Sequence.view.get r (index r (Plan.target s.back))).isSome then _ else _)=_
        rw [s.fetched z];rfl
theorem asked : Plan.ask.spec r=s.ask := by
  by_cases h : s.live
  · simp only [Contract.spec,chosen,if_pos h,Plan.lent,success,Adapter.Diagram.eval,interpret,List.map_cons,Option.map,
      s.referred h,s.loaded h,ask,dif_pos h];rfl
  · simp only [Contract.spec,chosen,if_neg h,ask,dif_neg h];rfl
end Scan
namespace Reply
variable (x : Reply)
local notation "p" => x.probe
local notation "r" => x.env
def yes_ := x.answer != 0
def dst := if x.yes_ then Plan.pos else Plan.advance (p).back
def role_ := Plan.scan x.dst Plan.back (Plan.bit x.yes_)
theorem chosen : Plan.respond.answer r=⟨true,[Plan.source,none,bits Plan.answer,x.role_],[]⟩ := by
  unfold Plan.respond Contract.answer Reply.env
  rw [Fields.dir,Fields.on,Fields.answer,Laws.atZero]
  by_cases h : x.answer.toNat=0
  · have no : x.yes_=false := by simp [yes_,←UInt64.toNat_inj,h]
    rw [if_pos h,role_,dst,no];rfl
  · have yes : x.yes_=true := by simp [yes_,←UInt64.toNat_inj,h]
    rw [if_neg h,role_,dst,yes];rfl
theorem pos_ : evaluate r x.dst=((p).next x.yes_).pos.toUInt64 := by
  have eq : evaluate r (Plan.pos+1)=((p).index+1).toUInt64 := by change (p).index.toUInt64+1=_;simp
  change evaluate r x.dst=(if x.yes_ || (p).back then (p).index else (p).index+1).toUInt64
  unfold dst Plan.advance
  cases x.yes_ <;> cases (p).back <;> first | rfl | exact eq
theorem encoded : value r x.role_=((p).next x.yes_).role := by
  have eq : evaluate r (Plan.bit x.yes_)=(flag x.yes_).toUInt64 := by cases x.yes_ <;> rfl
  simp only [role_,Plan.scan,Iterator.tuple_value,List.map_cons,List.map_nil,Laws.evalBits,pos_,eq];rfl
theorem responded : Plan.respond.spec r=x.spec := by
  simp only [Contract.spec,chosen,interpret,List.map_cons,Option.map,encoded];rfl
end Reply
def ask? := Delegate.lift Scan.ask Scan.env Scan.asked
def respond? := Delegate.lift Reply.spec Reply.env Reply.responded
end Separator

end Vive.Core.Reference.Library.Collection
