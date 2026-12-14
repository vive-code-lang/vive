-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Basic

/-! Propagate types of bare physical formals. A fact is queued
    only when its slot has no previous type. Element reads of a
    slice propagate its element spelling. Compatible scalar and
    host slots propagate their whole type across equality edges. -/
namespace Vive.Frontend.Layouts

abbrev Site := String × String
abbrev SlotId := Site × String
abbrev Facts := Std.HashMap SlotId String
abbrev Job := SlotId × String
abbrev Links := Std.HashMap SlotId (List SlotId)

structure Graph where
  elements : Links
  adjacent : Links
  hostNames : Std.HashSet String

structure Pending where
  facts : Facts
  work : List Job

def Pending.add (q : Pending) (ty : String) (id : SlotId) : Pending :=
  if q.facts.contains id then q else ⟨q.facts.insert id ty,(id,ty) :: q.work⟩

def Pending.offer (q : Pending) (dest : List SlotId) (ty : String) :=
  dest.foldl (fun q id => q.add ty id) q

def sliceType (ty : String) := ty.startsWith "slice<" && ty.endsWith ">"

@[inline] def Graph.carries (g : Graph) (ty : String) :=
  sliceType ty || ["word","owner","bool","str"].contains ty || g.hostNames.contains ty

def Graph.propagate (g : Graph) (job : Job) (q : Pending) : Pending :=
  let (id,ty) := job
  let q := if sliceType ty then q.offer (g.elements[id]?.getD []) ((ty.drop 6).dropRight 1) else q
  if g.carries ty then q.offer (g.adjacent[id]?.getD []) ty else q

-- The termination measure counts possible unassigned destinations
-- and pending work. A new fact removes its key from the first count.
private def targets (edges : Links) := edges.toList.flatMap (·.2)
private def unseen (keys : List SlotId) (facts : Facts) := keys.countP (!facts.contains ·)
private def rank (keys : List SlotId) (q : Pending) := unseen keys q.facts + q.work.length

private theorem target {e : Links} {src : SlotId} (h : k ∈ e[src]?.getD []) : k ∈ targets e := by
  cases eq : e[src]? <;> simp [eq] at h
  exact List.mem_flatMap.mpr ⟨(src,_),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr eq,h⟩

private theorem remaining (xs : List SlotId) (fresh : (facts : Facts).contains k ≠ true) :
    unseen xs (facts.insert k t) + xs.count k = unseen xs facts := by
  unfold unseen
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.countP_cons,List.count_cons,Std.HashMap.contains_insert] at *
    by_cases same : a = k
    · subst a
      simp [fresh] at *
      omega
    · simp [same,Ne.symm same] at *
      omega

private theorem add_rank (p : Pending) (key : k ∈ keys) : rank keys (p.add t k) ≤ rank keys p := by
  unfold Pending.add
  split
  · exact Nat.le_refl _
  · rename_i new
    have inv := remaining (t := t) keys new
    have count : 0 < keys.count k := List.count_pos_iff.mpr key
    simp only [rank,List.length_cons]
    omega

private theorem offer_rank (dest : List SlotId) (valid : ∀ k ∈ dest, k ∈ keys) (p : Pending) :
    rank keys (p.offer dest t) ≤ rank keys p := by
  induction dest generalizing p with
  | nil => exact Nat.le_refl _
  | cons k rest ih =>
    have first := add_rank (t := t) p (valid _ (.head _))
    exact Nat.le_trans (ih (fun k h => valid k (.tail _ h)) _) first

private def domain (g : Graph) := targets g.elements ++ targets g.adjacent

private theorem propagate_rank (g : Graph) (job : Job) (p : Pending) :
    rank (domain g) (g.propagate job p) ≤ rank (domain g) p := by
  obtain ⟨i,t⟩ := job
  have elements := offer_rank (keys := domain g) (t := (t.drop 6).dropRight 1) (g.elements[i]?.getD [])
    (fun _ h => List.mem_append.mpr (.inl (target h))) p
  have adjacent := offer_rank (keys := domain g) (t := t) (g.adjacent[i]?.getD [])
    (fun _ h => List.mem_append.mpr (.inr (target h)))
  unfold Graph.propagate
  dsimp only
  split <;> split
  all_goals first | exact Nat.le_refl _ | exact elements | exact adjacent _ | exact Nat.le_trans (adjacent _) elements

def Graph.walk (g : Graph) : Pending → Facts
  | ⟨facts,[]⟩ => facts
  | ⟨facts,job :: rest⟩ => g.walk (g.propagate job ⟨facts,rest⟩)
termination_by q => rank (domain g) q
decreasing_by exact Nat.lt_succ_of_le (propagate_rank ..)

def Graph.close (g : Graph) (facts : Facts) :=
  if g.adjacent.isEmpty && g.elements.isEmpty then facts else g.walk ⟨facts,facts.toList⟩

end Vive.Frontend.Layouts
