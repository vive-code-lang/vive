-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Join.Typing
import Vive.Core.Typing.Delta.Plain

/-! Formation of a frame is inductive under writes with valid origins.
    The formation test examines destinations syntactically. A retained
    product partition inherits its parents from the incoming state. -/
namespace Vive.Core.Check

open Typing

instance : Decidable (States.Bounded n s) := by unfold States.Bounded; infer_instance

private def field (s : SlotState) := s matches .borrowed _ (some _)

private theorem projected_iff (slot : Slot) :
    (∀ p f, s = SlotState.borrowed p (some f) → slot.ty.isLoan) ↔ (field s → slot.ty.isLoan) := by
  constructor
  · intro all named
    unfold field at named
    split at named <;> first | contradiction | exact all _ _ rfl
  intro use_ p f eq; subst s
  exact use_ rfl

private theorem mergeable_iff : Mergeable slot n s ↔
    States.Bounded n s ∧ (slot.canForget → forgettable slot ∧ s.parents = []) ∧ (field s → slot.ty.isLoan) :=
  ⟨fun h => ⟨h.bound,h.forget,(projected_iff slot).mp h.projected⟩,
   fun ⟨a,b,c⟩ => ⟨a,b,(projected_iff slot).mpr c⟩⟩

instance : Decidable (Mergeable slot n s) := decidable_of_iff _ mergeable_iff.symm

instance : Decidable (MergeableFrame slots f) :=
  decidable_of_iff (f.size = slots.size ∧ ∀ i ∈ List.range slots.size, Mergeable slots[i]! slots.size f[i]!)
    (by simp [MergeableFrame])

theorem MergeableFrame.bound (ok : MergeableFrame slots f) : ∀ s ∈ f.toList, States.Bounded slots.size s := by
  intro s mem
  obtain ⟨i,bound,eq⟩ := List.getElem_of_mem mem
  have hi : i < f.size := by simpa using bound
  have val : f[i]! = s := by simpa [getElem!_def,hi] using eq
  rw [←val]
  exact (ok.2 i (ok.1 ▸ hi)).bound

theorem MergeableFrame.write (ok : MergeableFrame slots f) (valid : i < slots.size → Mergeable slots[i]! slots.size v) :
    MergeableFrame slots (f.setIfInBounds i v) := by
  refine ⟨by simpa using ok.1,?_⟩
  intro j inside
  have bound : j < f.size := by rwa [ok.1]
  by_cases here : i = j
  · subst j; simpa [getElem!_def,bound] using valid inside
  simpa [getElem!_def,bound,here] using ok.2 j inside

def WritesOK (slots : Array Slot) (writes : List (Nat × SlotState)) :=
  ∀ p ∈ writes, p.1 < slots.size → Mergeable slots[p.1]! slots.size p.2

instance : Decidable (WritesOK slots writes) := by unfold WritesOK; infer_instance

theorem WritesOK.perform (ok : WritesOK slots writes) (start : MergeableFrame slots f) :
    MergeableFrame slots (applyChanges f writes) := by
  induction writes generalizing f with
  | nil => exact start
  | cons p ps ih =>
    exact ih (fun q h => ok q (List.mem_cons_of_mem p h)) (start.write (ok p List.mem_cons_self))

private theorem released (h : Mergeable slot n a) : Mergeable slot n .vacant :=
  ⟨by intro i h; contradiction,fun can => ⟨(h.forget can).1,rfl⟩,by intros; contradiction⟩

private theorem partition_at (hit : retainedPartition g (.unpack i fields) = some (j,r)) : i = j := by
  simp only [retainedPartition] at hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some.mp hit
  split at hit <;> try contradiction
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some.mp hit
  exact (Prod.mk.inj (Option.some.inj hit)).1

private theorem taken (ok : MergeableFrame slots f) (valid : i < slots.size) :
    Mergeable slots[i]! slots.size (takeState g f (.unpack i fields)) := by
  have old := ok.2 i valid
  unfold takeState
  cases hit : retainedPartition g (.unpack i fields)
  · exact released old
  rename_i result
  obtain ⟨j,r⟩ := result
  cases partition_at hit
  simp only [Join.held]
  refine ⟨?_,?_,by intros; contradiction⟩
  · intro k h
    exact ok.1 ▸ List.mem_range.mp (List.mem_filter.mp h).1
  intro can
  obtain ⟨drop_,nil⟩ := old.forget can
  refine ⟨drop_,?_⟩
  change (List.range f.size).filter f[i]!.parents.contains = []
  rw [nil]; simp

private theorem independent (none_ : ∀ a fields, op ≠ .unpack a fields) (ordinary : op ≠ .bank .cleanup) :
    updates g f op side = updates g #[] op side := by
  unfold updates
  split <;> try rfl
  · exact (ordinary rfl).elim
  simp only [takeState_vacant none_]

def Produces (g : Env) (op : Op) := ∀ side : Bool, WritesOK g.slots (updates g #[] op side)

instance : Decidable (Produces g op) := by unfold Produces; infer_instance

theorem Produces.run (ok : Produces g op) (input : MergeableFrame g.slots f) :
    MergeableFrame g.slots (Typing.result g f op side) := by
  apply WritesOK.perform (start := input)
  by_cases ordinary : op = .bank .cleanup
  · subst op
    cases side
    · exact ok false
    intro item mem hi
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact released (input.2 i hi)
  by_cases split_ : ∃ a fields, op = .unpack a fields
  · obtain ⟨i,ids,rfl⟩ := split_
    have initial := ok side
    have reg : Typing.edits (.unpack i ids) := rfl
    rw [updates_roles reg] at initial ⊢
    cases side
    · exact initial
    simp only [if_true,changes_unpack] at initial ⊢
    intro p mem inside
    rcases List.mem_append.mp mem with used | last
    · exact initial p (List.mem_append_left _ used) inside
    cases List.mem_singleton.mp last
    exact taken input inside
  rw [independent (by simpa using split_) ordinary]
  exact ok side

theorem Join.Aligned.typed_le (layout : Join.Aligned g slots) (size : a.size = slots.size)
    (h : (frames slots).le a b) : Fits g a b := by
  obtain ⟨size',at_⟩ := (frames_iff size).mp h
  exact layout.fits.mpr ⟨size,size',fun i hi => States.weakens (at_ i hi)⟩

end Vive.Core.Check
