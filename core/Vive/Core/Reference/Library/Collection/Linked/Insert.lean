-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Directory

/-! Insertion places an item in a vacant physical cell, then
    connects its handle to both adjacent segments. The prefixes
    and suffixes retain their order and original residents. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Arena
variable {a : Arena} {l r : List Node} {n : Node}
def insert (a : Arena) (prev : Link) (node : Node) (next : Link) :=
  ((a.connect prev node.id).connect node.id next).set node.id (some node.item)
theorem commute (a : Arena) (l r h : Link) (s) :
    (a.connect l r).set h s=(a.set h s).connect l r := by
  by_cases x : l=0 <;> by_cases y : r=0 <;> simp [connect,set,connectEnd,write,x,y]
theorem seating (free : a.Vacant n.id) (space : a.Fits n.id) :
    ∃ p q, (a.set n.id (some n.item)).chain p [n] q := by
  let i := addr n.id true
  let j := addr n.id false
  have l : i<a.links.size:=space.back
  have r : j<a.links.size:=space.front
  have at_ : slot n.id<a.rows.size := vacancy free
  exact ⟨a.links[i],a.links[j],⟨free.valid,by simp [cell,set,free.valid.1,at_],
    getElem?_pos a.links i l,getElem?_pos a.links j r⟩,True.intro⟩

theorem fills (live : a.chain 0 (l++r) 0) (d : distinct (l++r)) (slot : a.Vacant n.id) (fit : a.Fits n.id) :
    (a.insert (last l) n (first r)).chain 0 (l++n::r) 0 := by
  let table := a.set n.id (some n.item)
  let start := table.connect (last l) n.id
  have off := not_in slot.empty live
  have uniq : distinct ((l++[n])++r) := by rw [←List.append_cons]; exact attach d off
  have parts := (split_unique _ _).mp uniq
  have d' := (split_unique _ _).mp d
  obtain ⟨left,right⟩ := (join _ _).mp (set_chain live slot.valid.1 off (some n.item))
  obtain ⟨p,q,one⟩ := seating slot fit
  have before : start.chain 0 (l++[n]) q := segments left one (by simp) parts.1
  have after_ : start.chain (last l) r 0 := Arena.off right (tail_off d'.2.2) (fun _ => parts.2.2 _ (by simp [ids]))
  have bind := segments before after_ (fun _ => rfl) uniq
  rw [end_snoc,←List.append_cons] at bind
  rw [insert,commute,commute]; exact bind
theorem first_update (h : a.Represents (l++r)) (nz : n.id≠0) :
    (a.insert (last l) n (first r)).front=first (l++n::r) := by
  obtain ⟨before,_⟩ := (join _ _).mp h.chain
  simp only [insert,set,front_,nz,↓reduceIte,h.front,front_append]
  by_cases z : l=[]
  · subst l; rfl
  · have nz : last l≠0 := fun b => z ((last_iff before).mp b)
    rw [if_neg nz]; exact first_eq z
theorem last_update (h : a.Represents (l++r)) (nz : n.id≠0) :
    (a.insert (last l) n (first r)).back=last (l++n::r) := by
  obtain ⟨_,after_⟩ := (join _ _).mp h.chain
  simp only [insert,set,back_,nz,↓reduceIte,h.back,back_append,back_cons]
  by_cases z : r=[]
  · subst r; rfl
  · have nz : first r≠0 := fun b => z ((first_iff after_).mp b)
    rw [if_neg nz]; exact last_eq z
@[simp] theorem inserted (a : Arena) (u v) (n : Node) :
    (a.insert u n v).rows=a.rows.set! (slot n.id) (some n.item) := by simp [insert,set]
@[simp] theorem capacity (a : Arena) (u v) (n : Node) : (a.insert u n v).cap=a.cap := by simp [cap]
@[simp] theorem size (a : Arena) (u v) (n : Node) : (a.insert u n v).links.size=a.links.size := by simp [insert,set]
theorem more (h : a.Vacant n.id) : (a.insert p n q).count=a.count+1 := by
  unfold count; rw [inserted]; exact Sparse.Occupancy.add h.empty _
theorem addition (h : a.Represents (l++r)) (avail : a.Vacant n.id) (ok : a.Fits n.id) (bound : (l++n::r).length≤limit) :
    (a.insert (last l) n (first r)).Represents (l++n::r) :=
  ⟨first_update h avail.valid.1,last_update h avail.valid.1,attach h.distinct (not_in avail.empty h.chain),
    fills h.chain h.distinct avail ok,by rw [more avail,h.count]; simp; omega,bound⟩
theorem Represents.directory (h : a.Represents xs) (t v) : (a.directory t v).Represents xs :=
  ⟨h.front,h.back,h.distinct,directory_chain h.chain _ _,h.count,h.bounded⟩
end Arena
end Linked

end Vive.Core.Reference.Library.Collection
