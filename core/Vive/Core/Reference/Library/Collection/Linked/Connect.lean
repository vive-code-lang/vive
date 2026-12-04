-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Edge

/-! Joining two disjoint chain segments rewires the old tail and
    the new head. An empty side updates the corresponding root
    of the arena instead. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Arena
variable {a : Arena}
def connect (a : Arena) (l r : Link) := (a.connectEnd l false r).connectEnd r true l
@[simp] theorem front_ (a : Arena) (l r) : (a.connect l r).front=if l=0 then r else a.front := by
  simp only [connect,connectEnd,write,Bool.false_eq_true,↓reduceIte]
  split <;> split <;> rfl
@[simp] theorem back_ (a : Arena) (l r) : (a.connect l r).back=if r=0 then l else a.back := by
  simp only [connect,connectEnd,write,Bool.false_eq_true,↓reduceIte]
  split <;> split <;> rfl
@[simp] theorem rows_ (a : Arena) (l r) : (a.connect l r).rows=a.rows := by
  by_cases x : l=0 <;> by_cases y : r=0 <;> simp [connect,connectEnd,write,x,y]
@[simp] theorem link_size (a : Arena) (l r) : (a.connect l r).links.size=a.links.size := by
  by_cases x : l=0 <;> by_cases y : r=0 <;> simp [connect,connectEnd,write,x,y]
@[simp] theorem top_ (a : Arena) (l r) : (a.connect l r).top=a.top := by
  by_cases x : l=0 <;> by_cases y : r=0 <;> simp [connect,connectEnd,write,x,y]
@[simp] theorem free_ (a : Arena) (l r) : (a.connect l r).vacant=a.vacant := by
  by_cases x : l=0 <;> by_cases y : r=0 <;> simp [connect,connectEnd,write,x,y]
@[simp] theorem count_ (a : Arena) (l r) : (a.connect l r).count=a.count := by simp [count]
theorem off (chain : a.chain p xs q) (u : l≠0 → l ∉ ids xs) (v : r≠0 → r ∉ ids xs) :
    (a.connect l r).chain p xs q := intact (intact chain u _ _) v _ _
theorem segments (lh : a.chain 0 xs q) (rh : a.chain p ys s) (tail : ys=[] → s=0) (d : distinct (xs++ys)) :
    (a.connect (last xs) (first ys)).chain 0 (xs++ys) s := by
  let l := last xs
  let r := first ys
  obtain ⟨ld,rd,separate⟩ := (split_unique _ _).mp d
  let one := a.connectEnd l false r
  have left : one.chain 0 xs r := right lh ld r
  have more : one.chain p ys s := intact rh (tail_off separate) _ _
  have done : (one.connectEnd r true l).chain 0 xs r := intact left (head_off separate.symm) _ _
  have complete : (one.connectEnd r true l).chain l ys s := Arena.left more rd l
  have root : first ys s=r := by
    by_cases h : ys=[]
    · rw [tail h]
    · exact first_eq h
  rw [join,root]
  exact ⟨done,complete⟩
theorem unlinking (h : a.chain 0 (xs++n::ys) 0) (d : distinct (xs++ys)) :
    (a.connect (last xs) (first ys)).chain 0 (xs++ys) 0 := by
  obtain ⟨p,_,q⟩ := (join _ _).mp h
  exact segments p q (fun _ => rfl) d

theorem removeFront (h : a.Represents (xs++n::ys)) : (a.connect (last xs) (first ys)).front=first (xs++ys) := by
  have l := ((join _ _).mp h.chain).1
  rw [front_,h.front]
  by_cases e : xs=[]
  · subst xs; rfl
  · have pos : last xs≠0 := fun v => e ((last_iff l).mp v)
    rw [if_neg pos,front_append,front_append]; exact first_eq e
theorem removeBack (h : a.Represents (xs++n::ys)) : (a.connect (last xs) (first ys)).back=last (xs++ys) := by
  have r := ((join _ _).mp h.chain).2.2
  rw [back_,h.back]
  by_cases e : ys=[]
  · subst ys; simp [first]
  · have pos : first ys≠0 := fun v => e ((first_iff r).mp v)
    rw [if_neg pos,back_append,back_append,back_cons]; exact last_eq e

theorem set_chain (chain : a.chain p xs q) (pos : n≠0) (fresh : n ∉ ids xs) (v) :
    (a.set n v).chain p xs q := by
  apply copy chain
  intro m i l r mAt
  have diff : n≠m.id := fun e => fresh (List.mem_map.mpr ⟨m,i,e.symm⟩)
  exact ⟨mAt.valid,by rw [isolated _ _ _ pos diff,mAt.item],mAt.before,mAt.after⟩
def directory (a : Arena) (top vacant : Link) := {a with top,vacant}
theorem directory_chain (h : a.chain p xs q) (t v) : (a.directory t v).chain p xs q :=
  copy h (fun _ _ _ _ at_ => ⟨at_.valid,at_.item,at_.before,at_.after⟩)
def release (a : Arena) (n : Node) :=
  let prev := (a.near n.id true).getD 0
  let next := (a.near n.id false).getD 0
  let table := (a.connect prev next).write n.id false a.vacant
  (table.erase n).directory a.top n.id
theorem expose (at_ : a.At p n q) :
    a.release n = (((a.connect p q).write n.id false a.vacant).erase n).directory a.top n.id := by
  simp [release,at_.before,at_.after]
theorem remove (h : a.Represents (xs++n::ys)) : (a.release n).Represents (xs++ys) := by
  obtain ⟨uniq,fresh⟩ := middle h.distinct
  have origin := position h.chain
  let links := a.connect (last xs) (first ys)
  let free := links.write n.id false a.vacant
  rw [expose origin]
  have active : Resident free n := by
    change links.cell n.id=some n.item
    simpa [links,cell] using origin.item
  have count : free.count=a.count := count_ _ _ _
  have less := removed active
  have c := h.count
  have b := h.bounded
  simp only [List.length_append,List.length_cons] at c b
  have k := unlinking h.chain uniq
  have chain := set_chain (untouched k origin.valid.1 fresh false a.vacant) origin.valid.1 fresh none
  exact ⟨removeFront h,removeBack h,uniq,directory_chain chain _ _,by
    change (free.erase n).count=(xs++ys).length; rw [List.length_append]; omega,by rw [List.length_append]; omega⟩
end Arena
end Linked

end Vive.Core.Reference.Library.Collection
