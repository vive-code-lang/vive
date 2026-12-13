-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Model
import Vive.Core.Reference.Library.Collection.Linked.Contract
import Vive.Core.Reference.Library.Collection.Laws.Model

/-! Bind the model’s fields to the input names of the checked
    decision tree. The link word at either end is addressed by
    an exact, representable offset for each live handle. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
open Adapter (Diagram Formula)
structure Context extends State where
  iter : Iter := ⟨0,0,0⟩
  node : UInt64 := 0
  arg : UInt64 := 0
  incoming : Value := default
def State.bind (x : State) (i : Iter := ⟨0,0,0⟩) := Context.mk x i 0 0 default

theorem Arena.linkWord (a : Arena) (n : Link) (back : Bool) :
    a.links.toSubarray[addr n back]? = a.near n back := by
  simp [Arena.near,getElem?_def,Array.toSubarray,Subarray.size]; split
  · rename_i h
    change some (a.links[0+addr n back]'(by omega)) = some a.links[addr n back]
    simp
  · rfl

namespace Context
def word (r : Context) : String → UInt64
  | "first" => r.arena.front | "last" => r.arena.back
  | "top" => r.arena.top | "free" => r.arena.vacant
  | "front" => r.iter.front | "back" => r.iter.back | "left" => r.iter.left
  | "node" => r.node | _ => r.arg
def storage (r : Context) : (f : Form) → Store f
  | .sparse => r.arena.rows | .owner => (r.arena.id,r.arena.links)
  | f => Store.blank f
def input (r : Context) : Input :=
  {policy:=r.policy,mem:=r.mem,scalar:=r.word,object:=fun _ => r.incoming,store:=fun s => r.storage s.kind}
variable (r : Context)
@[simp] theorem list : value r.input Code.list=r.arena.pack := rfl
@[simp] theorem token : value r.input Code.iter=r.iter.pack := rfl
@[simp] theorem ix : evaluate r.input Code.left=r.iter.left := rfl
@[simp] theorem lends : value r.input Code.list.ref=r.arena.loan := rfl
@[simp] theorem side (rev : Bool) : evaluate r.input (Code.side rev)=r.arena.end_ rev := by cases rev <;> rfl
@[simp] theorem slot_ (rev : Bool) : evaluate r.input (Code.slot rev)=r.iter.end_ rev := by cases rev <;> rfl
@[simp] theorem isZero (v) : Question.test r.input (.cmp .eq v 0)=decide (evaluate r.input v=0) := by
  apply Bool.eq_iff_iff.mpr; simp [Question.test,IR.Cmp.eval]; rfl
theorem position (h : evaluate r.input n≠0) : index r.input (n-1)=slot (evaluate r.input n) := by
  rw [Laws.sub _ (by
    rw [Laws.atOne]
    have pos : index r.input n ≠ 0 := fun v => h (UInt64.toNat_inj.mp v)
    omega)]; rfl
theorem resident (h : evaluate r.input n≠0) :
    Code.rows.get r.input (index r.input (n-1))=r.arena.cell (evaluate r.input n) := by
  rw [position r h,Arena.cell,if_neg h]; rfl
theorem address (h : valid (evaluate r.input n)) (rev : Bool) :
    index r.input (Code.address n rev)=addr (evaluate r.input n) rev := by
  have bound : slot (evaluate r.input n)*2+1 < 2^64 := by unfold valid limit at h; unfold slot; omega
  let t := n-1
  have point : index r.input t=slot (evaluate r.input n) := position r h.1
  have scale : index r.input (t <<< (1 : Scalar))=slot (evaluate r.input n)*2 := by
    have sh : index r.input (t <<< (1 : Scalar))=(evaluate r.input t <<< (1:UInt64)).toNat := by
      unfold index evaluate
      change (Formula.evalWith _ _ (Formula.binary .shl _ _)).toNat=_
      rw [Formula.evalWith_binary]; rfl
    rw [sh,UInt64.toNat_shiftLeft]
    change (index r.input t <<< 1)%2^64=_
    rw [point,Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  change index r.input ((t <<< (1:Scalar))+(if rev then 0 else 1))=_
  rw [Laws.add _ (by rw [scale]; cases rev <;> simp <;> omega),scale]
  cases rev <;> rfl
theorem near (h : valid (evaluate r.input n)) (rev : Bool) :
    evaluate r.input (Code.near n rev)=(r.arena.near (evaluate r.input n) rev).getD 0 := by
  change ((r.arena.links.toSubarray[index r.input (Code.address n rev)]?).getD 0)=_
  rw [address r h,Arena.linkWord]
theorem bounded (h : valid (evaluate r.input n)) (rev : Bool) :
    Question.test r.input (.fits Code.links (Code.address n rev) 1)=(r.arena.near (evaluate r.input n) rev).isSome := by
  simp only [Question.test]
  rw [address r h]
  change decide (addr _ _ + 1 ≤ r.arena.links.size)=_
  apply Bool.eq_iff_iff.mpr; simp [Arena.near]; omega
theorem moved (b : Bool) (n : Scalar) : value r.input (Code.advance b n)=(r.iter.advance b (evaluate r.input n)).pack := by
  have repr (xs : List Term) : value r.input (tuple xs) = .record (xs.map (value r.input)) := Adapter.Payload.value_tuple ..
  cases b <;> simp only [Code.advance,Code.triple,Iter.advance,Iter.pack,repr,List.map_cons,List.map_nil,
    Laws.evalBits,Bool.false_eq_true,↓reduceIte,Laws.evaluateSub] <;> rfl
end Context
end Linked

end Vive.Core.Reference.Library.Collection
