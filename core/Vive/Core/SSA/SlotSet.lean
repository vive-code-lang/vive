-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.BitMask

/-! Slot sets for the SSA predecessor history. Most edges write only
    one or two slots. Longer paths can span many words. -/
namespace Vive.Core.SSA.Builder.History

private abbrev chunk (i : Nat) := i.toUInt64 >>> 6
@[inline] private def bitOf (i : Nat) := BitMask.wordBit i
@[inline] private def intersects (x b : UInt64) := x &&& b != 0

private theorem intersects_bit (i : Nat) : intersects (bitOf i) (bitOf i) := by
  have n : i.toUInt64.toNat%64 < 64 := Nat.mod_lt _ (by decide)
  have pow : 2^(i.toUInt64.toNat%64) < 2^64 := Nat.pow_lt_pow_of_lt (by decide) n
  simp only [intersects,UInt64.and_self,bne_iff_ne,ne_eq,←UInt64.toNat_inj,bitOf,BitMask.wordBit,UInt64.toNat_shiftLeft]
  simp only [show (1:UInt64).toNat=1 from rfl, show (0:UInt64).toNat=0 from rfl,
    Nat.one_shiftLeft,Nat.mod_eq_of_lt pow]
  exact Nat.ne_of_gt (Nat.pow_pos (by decide))

private theorem word_union : intersects (x ||| y) b = (intersects x b || intersects y b) := by
  have eq : (x ||| y) &&& b = (x &&& b) ||| (y &&& b) := by
    rw [←UInt64.toNat_inj]
    simp only [UInt64.toNat_and,UInt64.toNat_or]
    exact Nat.and_distrib_right ..
  apply Bool.eq_iff_iff.mpr
  simp only [intersects,eq,bne_iff_ne,Bool.or_eq_true,ne_eq,UInt64.or_eq_zero_iff]
  by_cases h : x &&& b = 0 <;> simp [h]

/-- A digital search tree of nonempty 64-bit words. The smallest word
    index in a subtree occupies its root. At depth d, bit d of every
    other index selects its child. Equal sets have the same shape. -/
inductive SlotSet where
  | nil
  | node (key bits : UInt64) (left right : SlotSet)
  deriving DecidableEq

@[inline] private def matchesWord (q t k v : UInt64) := q == k && intersects v t

private def SlotSet.testAt (d : SlotSet) (m q b : UInt64) : Bool :=
  match d with
  | .nil => false
  | .node k v l r =>
    matchesWord q b k v || (if intersects q m then testAt r (m+m) q b else testAt l (m+m) q b)

@[inline] private def SlotSet.member (s : SlotSet) (k b : UInt64) := s.testAt 1 k b
@[inline] def SlotSet.contains (s : SlotSet) (i : Nat) := s.member (chunk i) (bitOf i)
@[inline] def SlotSet.one (i : Nat) := SlotSet.node (chunk i) (bitOf i) .nil .nil
theorem SlotSet.contains_one (i : Nat) : (SlotSet.one i).contains i := by
  simp [one,contains,member,testAt,matchesWord,intersects_bit]

private abbrev SlotSet.Inserted (d : SlotSet) (m k v : UInt64) :=
  {out : SlotSet // ∀ q b, out.testAt m q b = (matchesWord q b k v || d.testAt m q b)}

@[inline] private def SlotSet.insertBelow (m k v j w : UInt64) (l r : SlotSet)
    (low : Unit → Inserted l (m+m) j w) (high : Unit → Inserted r (m+m) j w) :
    Inserted (.node k v l r) m j w :=
  if side : intersects j m then
    let a := high ()
    ⟨.node k v l a.val,by
      intro q b
      simp only [testAt,a.property]
      by_cases e : q=j
      · subst q; simp only [side,↓reduceIte]; simp [Bool.or_left_comm]
      · simp [matchesWord,beq_false_of_ne e]⟩
  else
    let a := low ()
    ⟨.node k v a.val r,by
      intro q b
      simp only [testAt,a.property]
      by_cases e : q=j
      · subst q; simp only [side,↓reduceIte]; simp [Bool.or_left_comm]
      · simp [matchesWord,beq_false_of_ne e]⟩

@[inline] private def SlotSet.insertAtRoot (m k v j w : UInt64) (l r : SlotSet)
    (low : (z h : UInt64) → Inserted l (m+m) z h) (high : (z h : UInt64) → Inserted r (m+m) z h) :
    Inserted (.node k v l r) m j w :=
  if eq : k=j then
    ⟨.node k (v ||| w) l r,by
      intro q b
      subst j
      simp only [testAt,matchesWord,word_union]
      cases q == k <;> simp [Bool.or_left_comm,Bool.or_comm,Bool.or_assoc]⟩
  else if k < j then insertBelow m k v j w l r (fun _ => low j w) (fun _ => high j w)
  else
    let a := insertBelow m j w k v l r (fun _ => low k v) (fun _ => high k v)
    ⟨a.val,by intro q b;rw [a.property];simp [testAt,Bool.or_left_comm]⟩

private def SlotSet.insert (s : SlotSet) (m j w : UInt64) : Inserted s m j w :=
  match s with
  | .nil => ⟨.node j w .nil .nil,by simp [testAt]⟩
  | .node k v l r => insertAtRoot m k v j w l r (insert l (m+m)) (insert r (m+m))

/-- Merge matching children, then insert the two roots. A lookup in
    the result sees exactly the bits present in either input. -/
private def SlotSet.union (x y : SlotSet) (m : UInt64) :
    {out : SlotSet // ∀ q b, out.testAt m q b = (x.testAt m q b || y.testAt m q b)} :=
  match x,y with
  | .nil,y => ⟨y,by simp [testAt]⟩
  | x,.nil => ⟨x,by simp [testAt]⟩
  | .node k v l r,.node j w a b =>
    let left := union l a (m+m)
    let right := union r b (m+m)
    let t := insertAtRoot m k v j w left.val right.val (insert left.val (m+m)) (insert right.val (m+m))
    ⟨t.val,by
      intro q bit
      rw [t.property]
      simp only [testAt,left.property,right.property]
      cases intersects q m <;> simp [Bool.or_comm,Bool.or_left_comm,Bool.or_assoc]⟩

@[inline] def SlotSet.join (a b : SlotSet) := (a.union b 1).val
theorem SlotSet.misses (a b : SlotSet) (h : ¬(a.join b).contains i) : ¬a.contains i ∧ ¬b.contains i := by
  simpa only [contains,member,join,(a.union b 1).property,Bool.or_eq_true,not_or] using h

@[inline] def SlotSet.empty (d : SlotSet) := d matches .nil
theorem SlotSet.empty_miss (d : SlotSet) (h : d.empty) (i : Nat) : ¬d.contains i := by
  cases d <;> simp_all [empty,contains,member,testAt]

end Vive.Core.SSA.Builder.History
