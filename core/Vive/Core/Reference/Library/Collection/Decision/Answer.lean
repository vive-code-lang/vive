-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Decision.Probe

/-! The decision transition checks the order code and
    distinguishes the final comparison from a narrowing
    step. Partition replies reuse the two extreme codes. -/
namespace Vive.Core.Reference.Library.Collection

namespace Decision

namespace Reply
variable (r : Reply)
@[simp] theorem left_ : index r.env Plan.rem=r.scan.remaining := UInt64.toNat_ofNat_of_lt' r.scan.fit.2.2.2
@[simp] theorem word_ : index r.env Plan.order=r.word.toNat := rfl
@[simp] theorem two : index r.env 2=2 := rfl
private def where_ (n : Nat) :=
  if r.scan.remaining=0 then (if n=0 then Plan.base+1 else Plan.base) else (if n<2 then Plan.mid else Plan.base)
private def hit (n : Nat) := if r.scan.matched n then (1:Scalar) else 0
private def response (part : Bool) :=
  let n := r.order part
  Plan.role (where_ r n) Plan.rem (hit r n)
private def valid_ (part : Bool) : Outcome := ⟨true,[Plan.data,none,bits Plan.order,response r part],[]⟩
private def invalid : Outcome := ⟨false,Plan.input,[]⟩
private theorem chosen (part : Bool) : (Plan.reply part).answer r.env=if r.order part≤2 then valid_ r part else invalid := by
  cases part <;>
    simp only [Plan.reply,Plan.answer,Plan.partition,Plan.next,Plan.last,Plan.responded,Contract.answer,
      Adapter.Diagram.eval,Laws.eq,Laws.le,Laws.lt,Laws.atZero,Laws.atOne,two,left_,word_,decide_eq_true_eq,
      Bool.false_eq_true,↓reduceIte,order]
  · by_cases ok : r.word.toNat≤2
    · have codes : r.word.toNat=0 ∨ r.word.toNat=1 ∨ r.word.toNat=2 := by omega
      rcases codes with e|e|e <;> by_cases last : r.scan.remaining=0 <;>
        simp [valid_,where_,response,hit,order,Scan.matched,e,last,success,Adapter.Diagram.eval]
    · simp [ok,invalid,refuse,Adapter.Diagram.eval]
  · by_cases before : r.word.toNat=0 <;> by_cases last : r.scan.remaining=0 <;>
      simp [before,last,valid_,where_,response,hit,order,Scan.matched,success,Adapter.Diagram.eval]
private theorem position (n) : evaluate r.env (where_ r n)=(r.scan.where_ n).toUInt64 := by
  have a : evaluate r.env (Plan.base+1)=(r.scan.base+1).toUInt64 := by change r.scan.base.toUInt64+1=_;simp
  unfold where_ Scan.where_; repeat' split
  all_goals first | rfl | exact a
private theorem held (n) : evaluate r.env (hit r n)=(bit (r.scan.matched n)).toUInt64 := by
  unfold hit bit;cases r.scan.matched n <;> rfl
private theorem state (part) : value r.env (response r part)=(r.after part).token := by
  simp only [response,Plan.role,Iterator.tuple_value,List.map_cons,List.map_nil,Laws.evalBits,position,held]
  rfl
theorem replied (part) : (Plan.reply part).spec r.env=r.spec part := by
  have params : (Plan.reply part).input=Plan.input := by cases part <;> rfl
  simp only [Contract.spec,chosen,params,spec]
  by_cases h : r.order part≤2
  · simp only [if_pos h,valid_,interpret,List.map_cons,Option.map,state];rfl
  · simp only [if_neg h];rfl
end Reply
def answer? (part : Bool) := Delegate.lift (answered part) Reply.env (fun r=>r.replied part)
end Decision

end Vive.Core.Reference.Library.Collection
