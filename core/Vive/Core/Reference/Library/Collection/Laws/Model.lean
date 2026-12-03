-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Sequence
import Vive.Core.Reference.Library.Body

/-! Interpret a read-only contract as a direct optional result over
    its named inputs. The concrete sequence and relative endpoints
    give the meaning of every loan and shared subrange. -/
namespace Vive.Core.Reference.Library.Collection

open Adapter (Diagram)
namespace Laws

def observed (r : Input) (xs : List Term) (n : Nat) (ans : Option (List Value)) : Adapter.Call :=
  let initial := interpret r (fill xs ++ List.replicate n none)
  let out := match ans with
    | some ys => interpret r (fill xs) ++ (ys.map some).toArray
    | none => initial
  ⟨initial,r.mem,r.policy,0,ans.isSome,out,r.mem⟩
theorem read (r : Input) (xs n t) :
    (readOnly xs n t).spec r = observed r xs n ((t.eval (Question.test r)).map (List.map (value r))) := by
  unfold Contract.spec Contract.answer readOnly
  simp only [Diagram.eval_bind,Diagram.eval]
  cases t.eval (Question.test r)
  · rfl
  · simp [observed,interpret,fill,List.map_append,List.map_map,Function.comp_def]

@[simp] theorem evalBits (r : Input) (w : Scalar) : value r (bits w) = Value.word (evaluate r w) := by cases w <;> rfl
@[simp] theorem evaluateArg (r : Input) (n : String) : evaluate r (arg n) = r.scalar n := rfl
@[simp] theorem evaluateLength (r : Input) (s : Source) : evaluate r (length s) = (s.len r).toUInt64 := rfl
@[simp] theorem evaluateSub (r : Input) (a b : Scalar) : evaluate r (a-b)=evaluate r a-evaluate r b :=
  Adapter.Formula.evalWith_binary ..
@[simp] theorem evaluateAdd (r : Input) (a b : Scalar) : evaluate r (a+b)=evaluate r a+evaluate r b :=
  Adapter.Formula.evalWith_binary ..
@[simp] theorem digit (r : Input) (n : Nat) : evaluate r (OfNat.ofNat n : Scalar) = n.toUInt64 := rfl
@[simp] theorem atArg (r : Input) (n : String) : index r (arg n) = (r.scalar n).toNat := rfl
@[simp] theorem atZero (r : Input) : index r 0=0 := rfl
@[simp] theorem atOne (r : Input) : index r 1=1 := rfl
theorem atLength (r : Input) (s : Source) (h : s.len r < 2^64) : index r (length s)=s.len r :=
  UInt64.toNat_ofNat_of_lt' h
theorem sub (r : Input) (h : index r b ≤ index r a) : index r (a-b)=index r a-index r b := by
  unfold index at *
  rw [evaluateSub,UInt64.toNat_sub_of_le]
  exact h
theorem add (r : Input) (h : index r a+index r b < 2^64) : index r (a+b)=index r a+index r b := by
  unfold index at *
  rw [evaluateAdd,UInt64.toNat_add,Nat.mod_eq_of_lt h]

def dense (s : Source) : Prop := Store.dense s.kind
def bounded (s : Source) (r : Input) := s.len r < 2^64
theorem length (r : Input) (h : dense s) : (s.view r).size=s.len r := Store.length _ h
theorem get (r : Input) (h : dense s) : s.get r i=(s.view r)[i]? := by
  rcases s with ⟨f,name⟩
  cases f <;> try contradiction
  all_goals rfl
theorem isSome (r : Input) (h : dense s) : (s.get r i).isSome=decide (i < s.len r) := by
  rw [get r h,←length r h]
  by_cases h : i < (s.view r).size <;> simp [h]

def descriptor (s : Source) (r : Input) (lo hi : Nat) :=
  let v := s.view r
  Value.slice v.array (v.start+lo) (v.start+hi)
@[simp] theorem partValue (r : Input) (s : Source) (i n : Scalar) :
    value r (part s i n) = descriptor s r (index r i) (index r i + index r n) := by
  unfold value part
  change Store.part (r.store s) _ _ = _
  simp [Store.part,descriptor,Source.view,Nat.add_assoc]
@[simp] theorem loanValue (r : Input) (s : Source) (i : Scalar) :
    value r (Sequence.loan s i) = Value.reference ((s.get r (index r i)).getD default) := rfl
@[simp] theorem has (r : Input) (s : Source) (i : Scalar) :
    Question.test r (.has s i)=(s.get r (index r i)).isSome := rfl
@[simp] theorem range (r : Input) (s : Source) (i n : Scalar) :
    Question.test r (.range s i n) = decide (index r i + index r n ≤ (s.view r).size) := rfl
@[simp] theorem le (r : Input) (a b : Scalar) :
    Question.test r (.cmp .le a b)=decide (index r a ≤ index r b) := by rfl
@[simp] theorem lt (r : Input) (a b : Scalar) :
    Question.test r (.cmp .lt a b)=decide (index r a < index r b) := by rfl
@[simp] theorem eq (r : Input) (a b : Scalar) :
    Question.test r (.cmp .eq a b)=decide (index r a = index r b) := by
  apply Bool.eq_iff_iff.mpr; simp [Question.test,index,IR.Cmp.eval,UInt64.toNat_inj]
end Laws

end Vive.Core.Reference.Library.Collection
