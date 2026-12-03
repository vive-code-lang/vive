-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Model

/-! A segment of a doubly linked chain retains both exterior
    neighbors. Either end may be removed from the segment while
    leaving all resident cells and links in their original arena. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
variable {a : Arena} {i : Iter}
@[simp] theorem head (n : Node) (xs : List Node) (f) : first (n::xs) f=n.id := rfl
@[simp] theorem end_snoc (xs : List Node) (n : Node) (f) : last (xs++[n]) f=n.id := by simp [last]
theorem first_eq (h : xs≠[]) : first xs p=first xs q := by cases xs <;> first | contradiction | rfl
theorem last_eq (h : xs≠[]) : last xs p=last xs q := first_eq (by simpa)
@[simp] theorem front_append (xs ys : List Node) (f) : first (xs++ys) f = first xs (first ys f) := by
  cases xs <;> rfl
@[simp] theorem back_cons (n : Node) (xs : List Node) (f) : last (n::xs) f=last xs n.id := by
  simp [last]
theorem Arena.join (xs ys) : a.chain p (xs++ys) q ↔ a.chain p xs (first ys q) ∧ a.chain (last xs p) ys q := by
  induction xs generalizing p with
  | nil => simp [chain,last,first]
  | cons n ns ih => simp [chain,ih,and_assoc]
theorem Arena.end_iff (xs : List Node) (n : Node) : a.chain p (xs++[n]) q ↔ a.chain p xs n.id ∧ a.At (last xs p) n q := by
  rw [join]; simp [chain,first]
theorem initial (h : a.Represents xs) : Iter.Covers a xs (Iter.start a) := by
  refine ⟨⟨0,0,h.chain⟩,fun _ => h.front,fun _ => h.back,?_⟩
  rw [Iter.start,h.count]
  exact UInt64.toNat_ofNat_of_lt' (by change xs.length < 2^64; have := h.bounded; unfold limit at this; omega)

def orient (rev : Bool) (xs : List Node) := if rev then xs.reverse else xs
def pick (rev : Bool) (xs : List Node) := (orient rev xs).head?
def rest (rev : Bool) (xs : List Node) := orient rev (orient rev xs).tail
def Iter.shift (a : Arena) (i : Iter) (rev : Bool) :=
  if i.left=0 then i else i.advance rev ((a.near (i.end_ rev) rev).getD 0)
def observations (a : Arena) (i : Iter) (rev : Bool) : Option Node → Prop
  | none => i.left=0
  | some n => i.left≠0 ∧ valid n.id ∧ i.end_ rev=n.id ∧ a.cell n.id=some n.item ∧ (a.near n.id rev).isSome

private theorem decrement {k : UInt64} (h : k.toNat=n+1) : k ≠ (0:UInt64) ∧ (k-1).toNat=n := by
  have pos : (1:UInt64) ≤ k := by change 1≤k.toNat; omega
  constructor
  · intro z; simp [z] at h
  · rw [UInt64.toNat_sub_of_le k 1 pos,h]; change n+1-1=n; omega
theorem moves (h : Iter.Covers a xs i) (rev : Bool) :
    observations a i rev (pick rev xs) ∧ Iter.Covers a (rest rev xs) (Iter.shift a i rev) := by
  by_cases vacant : xs=[]
  · subst xs
    have z : i.left=0 := UInt64.toNat_inj.mp h.size
    cases rev <;> simpa [pick,orient,rest,observations,z,Iter.shift] using h
  obtain ⟨⟨p,q,c⟩,first_,last_,left⟩ := h
  have l := first_ vacant
  have j := last_ vacant
  cases rev
  · obtain ⟨n,ns,rfl⟩ := List.exists_cons_of_ne_nil vacant
    obtain ⟨node,tail⟩ := c
    obtain ⟨pos,count⟩ := decrement left
    change i.front=n.id at l
    have nbr := node.after
    simp only [pick,orient,rest,List.head?_cons,List.tail_cons,Bool.false_eq_true,↓reduceIte,
      Iter.shift,Iter.end_,pos,l,nbr,Option.getD_some]
    refine ⟨⟨pos,node.valid,l,node.item,by rw [nbr]; rfl⟩,⟨⟨n.id,q,tail⟩,?_,?_,count⟩⟩
    · exact fun v => first_eq v
    · intro v; change i.back=last ns
      rw [j,back_cons]; exact last_eq v
  · obtain ⟨n,ns,eq⟩ := List.exists_cons_of_ne_nil (show xs.reverse≠[] by simpa)
    have split_ : xs=ns.reverse++[n] := by rw [←List.reverse_reverse xs,eq,List.reverse_cons]
    rw [split_] at c l j left
    obtain ⟨tail,node⟩ := (Arena.end_iff ns.reverse n).mp c
    simp only [List.length_append,List.length_singleton] at left
    obtain ⟨pos,count⟩ := decrement left
    rw [end_snoc] at j
    have nbr := node.before
    simp only [pick,orient,rest,↓reduceIte,eq,List.head?_cons,List.tail_cons,Iter.shift,Iter.end_,pos,j,nbr,Option.getD_some]
    refine ⟨⟨pos,node.valid,j,node.item,by rw [nbr]; rfl⟩,⟨⟨p,n.id,tail⟩,?_,?_,count⟩⟩
    · intro v; change i.front=first ns.reverse
      rw [l,front_append]; exact first_eq v
    · exact fun v => last_eq v

def reached (a : Arena) (h : Link) : Option Node → Prop
  | none => h=0
  | some n => h=n.id ∧ valid h ∧ a.cell h=some n.item
theorem located (h : a.Represents xs) (rev : Bool) : reached a (a.end_ rev) (pick rev xs) := by
  have inv := (moves (initial h) rev).1
  cases e : pick rev xs
  · have empty : xs=[] := by cases rev <;> simpa [pick,orient] using e
    cases rev <;> simp [reached,Arena.end_,h.front,h.back,empty,first,last]
  · rw [e] at inv
    obtain ⟨_,v,pos,item,_⟩ := inv
    change a.end_ rev = _ at pos
    rw [pos]; exact ⟨rfl,v,item⟩
end Linked

end Vive.Core.Reference.Library.Collection
