-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Construction
import Vive.Core.Reference.Library.Collection.Laws.Iterator

/-! A preflight plan selects either immediate refusal or a finite
    list of allocation requests. Failure retains the exact input
    frame and outstanding capacity in either case. -/
namespace Vive.Core.Reference.Library.Collection

namespace Construction
open Laws
open Adapter (Diagram)
structure Plan where
  args : Slots
  out : Slots
  orders : Option (List Bundle.Order)

def reject (r : Input) (args : Slots) : Adapter.Call := ⟨args,r.mem,r.policy,0,false,args,r.mem⟩
def Plan.spec (p : Plan) (r : Input) : Adapter.Call := match p.orders with
  | none => reject r p.args
  | some ds => Bundle.result r p.args p.out (Bundle.issue r.policy r.mem ds)
theorem Plan.preflight (p : Plan) (h : p.orders=none) : p.spec r=reject r p.args := by rw [spec,h]
theorem Plan.refused (p : Plan) (h : (p.spec r).ok=false) :
    (p.spec r).out=p.args ∧ (p.spec r).final.held=r.mem.held ∧
    (p.spec r).final.released=r.mem.released++
      (List.range' r.mem.owners ((p.spec r).final.owners-r.mem.owners)).reverse.toArray := by
  unfold spec at h ⊢
  cases d : p.orders
  · simp [reject]
  · rename_i orders
    let res := Bundle.issue r.policy r.mem orders
    have status : res.ok=false := by rw [d] at h; exact h
    obtain ⟨stop,err⟩ : ∃ v, res.denied=some v := by cases h : res.denied <;> simp_all [Bundle.Receipt.ok]
    have rollback := Bundle.rollback err
    dsimp only at rollback
    unfold res at status
    simp [Bundle.result,status,rollback,Nat.add_sub_cancel_left]
theorem Plan.acquired (p : Plan) (h : (p.spec r).ok) :
    ∃ orders, p.orders=some orders ∧ (p.spec r).out=p.out ∧
      (p.spec r).final={r.mem with
        attempts:=r.mem.attempts+Bundle.attempts orders
        held:=r.mem.held+Bundle.size orders
        owners:=r.mem.owners+Bundle.serial orders} := by
  cases o : p.orders
  · rw [p.preflight o] at h; contradiction
  · rename_i ds
    have ok : (Bundle.issue r.policy r.mem ds).ok := by rw [spec,o] at h; exact h
    exact ⟨ds,rfl,by simp [spec,o,Bundle.result,ok],by rw [spec,o]; exact Bundle.success ok⟩

theorem conditional (r : Input) (args : Fields) (q : Question) (l v : Collection.Tree Outcome) :
    (Contract.mk args (.branch q l v)).spec r =
      if q.test r then (Contract.mk args l).spec r else (Contract.mk args v).spec r := by
  simp only [Contract.spec,Contract.answer,Diagram.eval]; split <;> rfl
@[simp] theorem refusal (r : Input) (args : Fields) :
    (Contract.mk args (refuse args)).spec r=reject r (interpret r args) := rfl
def capacity (r : Input) := index r width
def in_ (r : Input) := #[none,word (r.scalar "capacity")]
def out_ (r : Input) (v : Value) := #[some v,word (r.scalar "capacity")]
def boxed (wrap : Bool) (x : Value) := if wrap then Value.record [x] else x
@[simp] theorem mark_eq (r : Input) (k : Kind) (n : Scalar) (stamp : Nat) :
    value r (mark k n stamp)=k.fresh (index r n) (r.mem.owners+stamp) := rfl
@[simp] theorem wrap_eq (r : Input) (w : Bool) (t : Term) : value r (wrap w t)=boxed w (value r t) := by
  cases w <;> rfl
@[simp] theorem zero_eq (r : Input) : value r zero=Value.word 0 := rfl
@[simp] theorem args_eq (r : Input) : interpret r input=in_ r := rfl
@[simp] theorem out_eq (r : Input) (t : Term) : interpret r (output t)=out_ r (value r t) := rfl
@[simp] theorem numeral (r : Input) : index r limit=9223372036854775807 := rfl
theorem multiply {r : Input} (h : index r a*index r b<2^64) :
    index r (Adapter.Formula.binary .mul a b)=index r a*index r b := by
  unfold index evaluate at *
  rw [Adapter.Formula.evalWith_binary]
  simp only [IR.Bin.eval,UInt64.toNat_mul,Nat.mod_eq_of_lt h]
def dense (r : Input) (heap : Bool) : Plan :=
  let cap := capacity r
  ⟨in_ r,out_ r (boxed heap (.buffer cap #[])),some [⟨.buffer,cap⟩]⟩
theorem vector_exact (r : Input) : (vector heap).spec r=(dense r heap).spec r := by
  rw [vector,Bundle.exact]
  simp only [args_eq,out_eq,wrap_eq,mark_eq]
  rfl
end Construction

end Vive.Core.Reference.Library.Collection
