-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Path

/-! Each sparse index lives on exactly its bucket chain or the
    free list. Deleting a node and inserting it in another chain
    changes only its classification, while preserving all walks. -/
namespace Vive.Core.Reference.Library.WordSet

structure Forest where
  dir : Directory
  path : Root → List Nat
abbrev Location := Nat → Option Root
def place (at_ : Location) (i : Nat) (target : Option Root) : Location := fun j => if j=i then target else at_ j
@[simp] theorem twice (l : Location) (i a b) : place (place l i a) i b = place l i b := by
  funext j; by_cases e : j=i <;> simp [place,e]

def Directory.detach (d : Directory) (p : Addr) (i : Nat) := d.set p (d.links (.link i))
def Directory.thread (d : Directory) (p : Addr) (i : Nat) := (d.detach p i).set (.link i) (d.links vacant)

namespace Forest
def blank (c id : Nat) : Forest := ⟨Directory.blank c id,fun _ => []⟩
def update (f : Forest) (r : Root) (xs : List Nat) := fun u => if u=r then xs else f.path u
def remove (f : Forest) (r : Root) (a : List Nat) (i : Nat) (b : List Nat) : Forest :=
  ⟨f.dir.set (pred (.head r) a) (f.dir.links (.link i)),f.update r (a++b)⟩
def insert (f : Forest) (r : Root) (a : List Nat) (i : Nat) (b : List Nat) : Forest :=
  let p := pred (.head r) a
  ⟨(f.dir.set (.link i) (f.dir.links p)).set p (encode i),f.update r (a++i::b)⟩

structure Valid (f : Forest) (l : Location) : Prop where
  mem : ∀ r i, i∈f.path r ↔ l i = some r
  unique : ∀ r, (f.path r).Nodup
  walk : ∀ r, Walk f.dir.links (.head r) (f.path r)

variable {l : Location} {f : Forest} {r s : Root} {i : Nat} {a b : List Nat}
theorem initial (c id : Nat) : (blank c id).Valid (fun _ => none) :=
  ⟨fun _ _ => by simp [blank],fun _ => List.nodup_nil,fun _ => .nil rfl⟩
theorem Valid.separate (h : f.Valid l) (ne : r≠s) : WordSet.separate (f.path r) (f.path s) :=
  fun i m n => ne (Option.some.inj (((h.mem r i).mp m).symm.trans ((h.mem s i).mp n)))
theorem Valid.absent (h : f.Valid l) (no : l i=none) (s : Root) : i∉f.path s := by rw [h.mem,no]; simp
theorem Valid.routed (h : f.Valid l) (m : f.path r=a++b) : Walk f.dir.links (pred (.head r) a) b :=
  (m ▸ h.walk r).rest

private theorem unique_ (u : (a++i::b).Nodup) : (a++b).Nodup ∧ i∉a++b := by
  rw [List.mem_append,not_or]
  obtain ⟨x,y,z⟩ := List.pairwise_append.mp u
  obtain ⟨notin,v⟩ := List.nodup_cons.mp y
  exact ⟨List.pairwise_append.mpr ⟨x,v,fun p t q k => z p t q (.tail _ k)⟩,fun t => z i t i (.head _) rfl,notin⟩
private theorem more (u : (a++b).Nodup) (n : i∉a++b) : (a++i::b).Nodup := by
  rw [List.mem_append,not_or] at n
  obtain ⟨x,y,z⟩ := List.pairwise_append.mp u
  refine List.pairwise_append.mpr ⟨x,List.nodup_cons.mpr ⟨n.2,y⟩,?_⟩
  intro p m q k
  rcases List.mem_cons.mp k with rfl | t
  · exact fun e => n.1 (e ▸ m)
  · exact z p m q t

private theorem untouched (h : f.Valid l) (ne : r≠s) (eq : f.path r=a++b) :
    Avoid (pred (.head r) a) (f.path s) :=
  (Avoid.root _ _).pred (fun _ t => h.separate ne _ (eq.symm ▸ List.mem_append_left _ t))
private theorem heads (h : s≠r) : Addr.head s ≠ pred (.head r) a := pred_ne (by simpa) (Avoid.root _ _)

theorem Valid.remove (h : f.Valid l) (eq : f.path r=a++i::b) :
    (f.remove r a i b).Valid (place l i none) := by
  have t : (a++i::b).Nodup := eq ▸ h.unique r
  have u := unique_ t
  have rw_ (s) : (f.remove r a i b).path s=if s=r then a++b else f.path s := rfl
  refine ⟨?_,?_,?_⟩
  · intro s j
    rw [rw_,place]
    by_cases same : s=r
    · subst s
      by_cases same : j=i
      · subst j; simp [u.2]
      · simp [same,←h.mem,eq]
    · by_cases x : j=i
      · subst j
        have gone : i∉f.path s := h.separate (Ne.symm same) _ (by simp [eq])
        simp [same,gone]
      · simp [x,same,h.mem]
  · intro s; rw [rw_]; split
    · exact u.1
    · exact h.unique s
  · intro s; rw [rw_]; split
    · subst s; exact Walk.remove (eq ▸ h.walk r) t
    · rename_i ne; exact (h.walk s).write (heads ne) (untouched h (Ne.symm ne) eq) _

theorem Valid.insert (h : f.Valid l) (eq : f.path r=a++b) (no : l i=none) :
    (f.insert r a i b).Valid (place l i (some r)) := by
  have t : (a++b).Nodup := eq ▸ h.unique r
  have notin : i∉a++b := eq ▸ h.absent no r
  have rw_ (s) : (f.insert r a i b).path s=if s=r then a++i::b else f.path s := rfl
  refine ⟨?_,?_,?_⟩
  · intro s j
    rw [rw_,place]
    by_cases sr : s=r
    · subst s; by_cases ji : j=i <;> simp [ji,←h.mem,eq]
    · by_cases ji : j=i <;> simp [sr,Ne.symm sr,ji,h.mem,no]
  · intro s; rw [rw_]; split
    · exact more t notin
    · exact h.unique s
  · intro s; rw [rw_]; split
    · subst s; exact Walk.insert (eq ▸ h.walk r) t notin
    · rename_i ne
      exact ((h.walk s).write (by simp) (Avoid.out (h.absent no s)) _).write (heads ne) (untouched h (Ne.symm ne) eq) _

/-- Splice an occupied slot out of its bucket and prepend it to the free list. -/
def recycle (f : Forest) (r : Root) (a : List Nat) (i : Nat) (b : List Nat) : Forest :=
  let rest := f.remove r a i b
  rest.insert none [] i (rest.path none)

theorem Valid.recycle (h : f.Valid l) (hit : f.path r=a++i::b) :
    (f.recycle r a i b).Valid (place l i (some none)) := by
  have fresh : place l i none i=none := if_pos rfl
  have free := (h.remove hit).insert (r:=none) (a:=[]) rfl fresh
  rw [twice] at free
  exact free

theorem recycled (h : (pred (.head r) a).backed f.dir.cap) :
    (f.recycle r a i b).dir=(f.dir.thread (pred (.head r) a) i).set vacant (encode i) := by
  let p := pred (.head r) a
  let d := f.dir.detach p i
  have ne : vacant≠p := by
    intro eq
    change p.backed f.dir.cap at h
    rw [←eq] at h
    exact h
  have keep : d.links vacant=f.dir.links vacant := other _ ne _
  change (d.set (.link i) (d.links vacant)).set vacant (encode i)=_
  rw [keep];rfl
end Forest

end Vive.Core.Reference.Library.WordSet
