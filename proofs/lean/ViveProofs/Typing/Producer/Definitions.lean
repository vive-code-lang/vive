-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Retirement.Scope
import Vive.Core.Typing.Delta.Overlay

/-! Reaching definitions for a single slot. A partition of a resource or
    a scoped record keeps the parent's dependencies. A predicate on the
    partition therefore uses its incoming flag as well as the new tag. -/
namespace ViveProofs.Typing.Producer.Residence
open Vive.Core Vive.Core.Typing

variable (prop : SlotState → Bool)

private def scan (i : Nat) (flag : Bool) (writes : List (Nat × SlotState)) :=
  writes.foldl (fun prev (j,st) => if i = j then prop st else prev) flag

private def afterWrite (flag : Bool) (st : SlotState) :=
  prop st && (flag || !(st matches .partitioned ..))

def mark (i : Nat) (flag : Bool) (written : List (Nat × SlotState)) :=
  scan (afterWrite prop flag) i flag written

/-- Bank cleanup determines destinations from the declared frame width. -/
def writes (g : Env) (op : Op) (success : Bool) :=
  updates g (if op matches .bank .cleanup then entry g else #[]) op success

def effect (g : Env) (i : Nat) (flag : Bool) (op : Op) (success : Bool) := mark prop i flag (writes g op success)

/-- A potential rebase changes the immediate parent of a returned
    window. It leaves all other slot identities intact. -/
def rebasing (g : Env) (op : Op) :=
  if (endingSlots op).isEmpty then [] else returnedWindows g

def transfer (g : Env) (i : Nat) (flag : Bool) (op : Op) (success : Bool) :=
  effect prop g i (flag && !(rebasing g op).contains i) op success

def InheritsParents := ∀ v ps r, ps ⊆ v.parents → prop v → prop (.partitioned [] r) → prop (.partitioned ps r)

variable {prop} {test : SlotState → Bool}

private theorem scan_ok (small : ∀ v, test v = true → prop v = true) (writes : List (Nat × SlotState)) (hi : i < f.size) (valid : b = true → prop f[i]! = true)
    (new_ : scan test i b writes) : prop (applyChanges f writes)[i]! = true := by
  induction writes generalizing f b with
  | nil => exact valid new_
  | cons pair ws ih =>
    obtain ⟨j,st⟩ := pair
    let updated := f.setIfInBounds j st
    have bound : i < updated.size := by simpa [updated] using hi
    change prop (applyChanges updated ws)[i]! = true
    change scan test i (if i = j then test st else b) ws = true at new_
    refine ih bound ?_ new_
    intro ok
    have slot := Check.Flow.set_cell f j i st
    change updated[i]! = _ at slot
    rw [slot]
    by_cases here : i = j
    · subst j
      simp [hi]
      exact small st (by simpa using ok)
    simp [Ne.symm here,valid (by simpa [here] using ok)]

private theorem mark_ok (written : List (Nat × SlotState)) (hi : i < f.size)
    (valid : b = true → prop f[i]! = true) (new_ : mark prop i b written) : prop (applyChanges f written)[i]! :=
  scan_ok (test:=afterWrite prop b) (fun _ h => (Bool.and_eq_true_iff.mp h).1) written hi valid new_

private theorem mark_tail (ws : List (Nat × SlotState)) :
    mark prop i b (ws ++ [(j,v)]) = if i = j then afterWrite prop b v else mark prop i b ws := by
  simp only [mark,scan,List.foldl_append,List.foldl_cons,List.foldl_nil]

private theorem writes_eq (none_ : retainedPartition g op = none) (width : f.size = g.slots.size) : updates g f op b = writes g op b := by
  unfold writes updates
  split <;> try rfl
  · simp [entry,width]
  simp only [takeState,none_]

private theorem unpacked (part : retainedPartition g op = some (j,r)) : ∃ ids, op = .unpack j ids := by
  have test := part
  unfold retainedPartition at test
  split at test <;> try contradiction
  cases Check.partition_at part
  exact ⟨_,rfl⟩

private theorem selected (part : retainedPartition g (.unpack j ids) = some (j,r)) :
    writes g (.unpack j ids) true = group ids (writeState g (.unpack j ids)) ++ [(j,.partitioned [] r)] := by
  unfold writes
  rw [updates_roles (by rfl),changes_unpack]
  simp [takeState,part]

theorem effect_ok (inherited : InheritsParents prop) (width : f.size = g.slots.size) (hi : i < f.size)
    (valid : b = true → prop f[i]! = true) (new_ : effect prop g i b op yes) : prop (result g f op yes)[i]! := by
  cases part : retainedPartition g op
  · rw [result,writes_eq part width]
    exact mark_ok _ hi valid new_
  rename_i home
  obtain ⟨j,r⟩ := home
  obtain ⟨ids,rfl⟩ := unpacked part
  cases yes
  · rw [refusal_edits (by rfl)]
    exact valid new_
  rw [effect,selected part,mark_tail] at new_
  rw [result_edits (by rfl),changes_unpack,apply_tail,←Array.set!_eq_setIfInBounds,Check.Flow.set_cell]
  by_cases same : i = j
  · subst j
    simp only [ite_true,afterWrite,Bool.not_true,Bool.or_false,Bool.and_eq_true] at new_
    have inside : i < (applyChanges f (group ids (writeState g (.unpack i ids)))).size := by simpa using hi
    simp only [inside,true_and,if_true,takeState,part]
    apply inherited _ _ _ _ (valid new_.2) new_.1
    intro k hit
    have mem := List.contains_iff_mem.mp (List.mem_filter.mp hit).2
    simpa [getElem!_def,hi] using mem
  simp only [if_neg same] at new_
  simp only [Ne.symm same,false_and,if_false]
  exact mark_ok _ hi valid new_

private theorem before (off : (rebasing g op).contains i = false) :
    (retire g f op)[i]! = f[i]! := by
  unfold rebasing at off
  split at off
  · rename_i none_
    simp [retire,WindowOrigins.image,WindowOrigins.sweep,none_]
  rw [Check.Flow.Retirement.slot,if_neg (by simpa using off)]

theorem transfer_ok (inherited : InheritsParents prop) (width : pt.frame.size = g.slots.size) (hi : i < pt.frame.size)
    (valid : b = true → prop pt.frame[i]! = true) (new_ : transfer prop g i b op side) :
    prop (Typing.advance g pt op side).frame[i]! := by
  have size := ((Fits.refl width).retired op).1
  have after_ : i < (retire g pt.frame op).size := by omega
  apply effect_ok inherited size after_ _ new_
  intro flag
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at flag
  rw [before flag.2]
  exact valid flag.1

end ViveProofs.Typing.Producer.Residence
