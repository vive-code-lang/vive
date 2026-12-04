-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Cloning.Builder

/-! Extension from the same vector fixes the stop at
    acquisition. The source loan points into the live prefix
    of the current buffer. -/
namespace Vive.Core.Reference.Library.Collection

namespace Cloning
namespace Within

open Build (token dest item packed state)
def root := Compacting.Plan.vector
def active := Question.cmp .lt index_ amount
def loan := Sequence.loan root index_
def next : Contract := readOnly [token.ref] 1 (.branch active (.branch (.has root index_) (yes [loan]) no) no)
def newToken := state packed.revised (index_+1) amount
def put : Contract :=
  let args := [some token,some item]
  let bad := refuse args
  ⟨args,.branch active (.branch (.edit packed) (success [newToken,none]) bad) bad⟩
def close (early : Bool) : Contract :=
  let args := [some token,none]
  let ok := success [none,dest]
  ⟨args,if early then ok else .branch (.cmp .eq index_ amount) ok (refuse args)⟩
def original (b : Builder) := if b.pos<b.total then b.dest[b.pos.toNat]? else none
def call (b : Builder) (args : Slots) (out : Option Slots) : Adapter.Call :=
  ⟨args,b.src.mem,b.src.policy,0,out.isSome,out.getD args,b.src.mem⟩
def source (b : Builder) :=
  let v := some (Value.reference b.token)
  call b #[v,none] ((original b).map fun x => #[v,some (.reference x)])
def append_ (b : Builder) := call b #[some b.token,some b.item]
  (if b.pos<b.total ∧ b.dest.size<b.cap then some #[some b.arrived.token,none] else none)
def finish (early : Bool) (b : Builder) := call b #[some b.token,none]
  (if early || b.pos=b.total then some #[none,some b.vector] else none)
variable (b : Builder)
private theorem flag : Question.test b.plan active=decide (b.pos<b.total) := rfl
private theorem got : root.get b.plan (index b.plan index_)=b.dest[b.pos.toNat]? := Store.denseGet ..
private theorem watched : next.spec b.plan=source b := by
  have has : Question.test b.plan (.has root index_)=(b.dest[b.pos.toNat]?).isSome := congrArg Option.isSome (got b)
  unfold next readOnly Contract.spec Contract.answer source original
  simp only [Adapter.Diagram.eval_bind,Adapter.Diagram.eval,flag,has]
  by_cases a : b.pos<b.total
  · simp only [a,decide_true,↓reduceIte]
    cases h : b.dest[b.pos.toNat]?
    · rfl
    · rename_i x
      have l : value b.plan loan=Value.reference x := by
        change Value.reference ((root.get b.plan (index b.plan index_)).getD _)=_;rw [got,h];rfl
      change call b _ (some #[_,some (value b.plan loan)])=_
      rw [l];rfl
  · simp only [a,decide_false,Bool.false_eq_true,↓reduceIte];rfl
private theorem appended : put.spec b.plan=append_ b := by
  have ok : Question.test b.plan (.edit packed)=decide (b.dest.size<b.cap) := by
    change (Mutation.Edit.push.perform b.vector 0 b.item).ok=_
    by_cases h : b.dest.size<b.cap <;>
      simp [Mutation.Edit.perform,Builder.vector,Mutation.return_,Mutation.keep,h,Nat.not_le.mpr,Nat.le_of_not_gt]
  unfold put Contract.spec Contract.answer append_
  simp only [Adapter.Diagram.eval,flag,ok,decide_eq_true_eq]
  by_cases a : b.pos<b.total
  · by_cases h : b.dest.size<b.cap
    · have token_ : value b.plan newToken=b.arrived.token := by
        have v : value b.plan packed.revised=b.arrived.vector := by
          change (packed.result b.plan).table=_;rw [b.inserted h];rfl
        simp [newToken,state,v];rfl
      simp only [a,h,and_self,↓reduceIte]
      change call b _ (some #[some (value b.plan newToken),none])=_
      rw [token_];rfl
    · simp only [a,h,and_false,↓reduceIte];rfl
  · simp only [a,false_and,↓reduceIte];rfl
private theorem returned (early : Bool) : (close early).spec b.plan=finish early b := by
  have eq : Question.test b.plan (.cmp .eq index_ amount)=decide (b.pos=b.total) := rfl
  cases early
  · simp only [close,Contract.spec,Contract.answer,finish,Bool.false_eq_true,↓reduceIte,Bool.false_or,Adapter.Diagram.eval,eq]
    cases decide (b.pos=b.total) <;> rfl
  · rfl
def source? := Delegate.lift source Builder.plan watched
def append? := Delegate.lift append_ Builder.plan appended
def finish? (early) := Delegate.lift (finish early) Builder.plan (fun b=>returned b early)
end Within
end Cloning

end Vive.Core.Reference.Library.Collection
