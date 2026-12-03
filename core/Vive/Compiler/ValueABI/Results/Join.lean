-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Results.Bindings

/-! A join preserves shared facts and aliases. If both incoming
states know a home contains a word but disagree on its identity,
allocate a fresh identity and retain the hull of the incoming
intervals in raw and sign-biased order. -/
namespace Vive.Compiler.ValueABI.Results
open Vive.Core Reference
variable {entry : Plan}

def Covers (s : Bindings entry) (slots : Slots) := ∃ w, Known s slots w

def Merged (left right : Bindings entry) :=
  { m : Bindings entry // ∀ slots, Covers left slots ∨ Covers right slots → Covers m slots }

private def both (s : Bindings entry) (i : Nat) (raw key : Interval) :=
  (s.bounded i raw).narrow (.biased s.next) key

theorem unchanged {slots : Slots} (present : slots[i]? = some v) : slots.set! i v = slots := by
  obtain ⟨inside,same⟩ := Array.getElem?_eq_some_iff.mp present
  subst v
  simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds,inside]

private theorem enrich (s : Covers mid slots) (has : slots[i]? = some (some (.word v)))
    (raw : Interval.Covers a v) (key : Interval.Covers b (v ^^^ sign)) :
    Covers (both mid i a b) slots := by
  obtain ⟨w,k⟩ := s
  obtain ⟨z,h,value⟩ := k.fresh (i := i) v
  rw [unchanged has] at h
  refine ⟨z,?_⟩
  apply Known.narrow
  · apply h.narrow
    simpa [Atom.get,value] using raw
  · simpa [Atom.get,value] using key

private def supplements {a b : Bindings entry} (mid : Merged a b) (i : Nat) : Merged a b :=
  match l : a.homes[i]?.join, r : b.homes[i]?.join with
  | some x, some y =>
    if x = y then mid else
    let raw := (a.infer x).hull (b.infer y)
    let key := (a.infer (flip x)).hull (b.infer (flip y))
    ⟨both mid.val i raw key,by
      intro slots state
      have known := mid.property slots state
      rcases state with ⟨w,h⟩ | ⟨w,h⟩
      · apply enrich known (h.env.cell i x l)
        · exact Interval.hull_cover (.inl (h.infer x))
        · rw [← flip_get]
          exact Interval.hull_cover (.inl (h.infer (flip x)))
      · apply enrich known (h.env.cell i y r)
        · exact Interval.hull_cover (.inr (h.infer y))
        · rw [← flip_get]
          exact Interval.hull_cover (.inr (h.infer (flip y)))⟩
  | _,_ => mid

private def learnAll (s : Bindings entry) : Facts → Bindings entry
  | [] => s
  | f :: fs => learnAll (s.learn f.test f.taken) fs

private theorem learned (h : Known s slots w) (facts : Holds w fs) : Known (learnAll s fs) slots w := by
  induction fs generalizing s with
  | nil => exact h
  | cons _ _ ih =>
    obtain ⟨head,tail⟩ := holds_cons.mp facts
    exact ih (h.learn head) tail

private def retain (s : Bindings entry) : List Plan → Bindings entry
  | [] => s
  | p::ps => retain (s.require p) ps

private theorem retained {ps : List Plan} (h : Known s slots w) (ok : ∀ p ∈ ps, p.run w) : Known (retain s ps) slots w := by
  induction ps generalizing s with
  | nil => exact h
  | cons _ _ ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    exact ih (h.require head) tail

private def shared (a b : Bindings entry) (size : a.homes.size = b.homes.size) : Merged a b :=
  let mid := Bindings.initial entry (common a.homes b.homes)
  let facts := a.facts.filter b.facts.contains
  let plans := a.plans.filter b.plans.contains
  ⟨retain (learnAll mid facts) plans,by
    intro slots
    rintro (⟨w,h⟩ | ⟨w,h⟩)
    · refine ⟨w,retained (learned (Known.initial h.valid h.env.left) ?_) ?_⟩
      · exact fun f hf => h.path f (List.mem_filter.mp hf).1
      · exact fun p hp => h.extra p (List.mem_filter.mp hp).1
    · refine ⟨w,retained (learned (Known.initial h.valid (h.env.right size)) ?_) ?_⟩
      · exact fun f hf => h.path f (List.contains_iff_mem.mp (List.mem_filter.mp hf).2)
      · exact fun p hp => h.extra p (List.contains_iff_mem.mp (List.mem_filter.mp hp).2)⟩

def join? (a b : Bindings entry) : Option (Merged a b) :=
  if equal : a.homes.size = b.homes.size then
    some (a.homes.size.fold (fun i _ m => supplements m i) (shared a b equal))
  else none

end Vive.Compiler.ValueABI.Results
