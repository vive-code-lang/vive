-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Scalar.Decision

/-! A successful language-level read-only decision justifies a
    preservation obligation at every relevant input position.
    A native leaf promises its declared retained or read-only input. -/
namespace ViveProofs.Inputs.Scalar
open Vive.Core

def Promise (d : Proc) (i : Nat) :=
  Foreign.retainedInput d i ∨ ∃ w, d.nativeLeaf = some (.linked w) ∧ i ∈ w.readOnly

def Accepts (q : CheckedProc) (i : Nat) (active : Available) :=
  if q.decl.nativeLeaf.isSome then Promise q.decl i else Body q i active

def Obligations (g : Checked) (active : Available) :=
  ∀ e, active e → ∃ q, g.findProc? e.1 = some q ∧ Accepts q e.2 active

def Assured (g : Checked) (r : ScalarInputs.Formal) := ∃ active, active r ∧ Obligations g active

private theorem direct_primitive (ok : Range.preservesSlot i op) : ScalarInputs.primitiveKeeps i op := by
  have same : ScalarInputs.written true op = Range.writtenSlots true op := by
    unfold ScalarInputs.written
    split <;> first | contradiction | rfl
  unfold ScalarInputs.primitiveKeeps
  rw [same]
  cases hit : Range.writtenSlots true op <;> simp [Range.preservesSlot,hit] at ok
  simpa using ok

private theorem direct_permits {i ins} (safe : ScalarInputs.keeps i ins) : Kind.word.permits a i ins := by
  unfold Kind.permits
  split
  · rename_i n ts args w yes no
    intro j m
    have h := List.mem_of_getElem? m
    simp [ScalarInputs.keeps,ScalarInputs.untouched,h] at safe
  · exact direct_primitive safe
  · trivial

theorem Check.accepts (h : Check grants q i active) : Accepts q i active := by
  unfold Accepts
  by_cases native : q.decl.nativeLeaf.isSome
  · rw [if_pos native]
    have ordinary (r : Body q i active) : Promise q.decl i := .inl (by simpa [ScalarInputs.eligible,native] using r.1)
    unfold Check at h
    split at h
    · exact ordinary h
    · rename_i w source
      split at h
      · exact .inr ⟨w,(provider_iff _).mp source,h⟩
      · exact ordinary h
  · rw [if_neg native]
    have e : q.decl.nativeLeaf = none := by cases eq : q.decl.nativeLeaf <;> simp_all
    simpa [Check,provider?,e] using h

theorem Obligations.body (h : Obligations g active) (member : active (n,i)) (found : g.findProc? n = some q) :
    Accepts q i active := by
  obtain ⟨_,hit,a⟩ := h _ member
  cases Option.some.inj (hit.symm.trans found)
  exact a

private theorem one (found : g.findProc? n = some q) (test : Accepts q i (· = (n,i))) : Assured g (n,i) :=
  ⟨(· = (n,i)),rfl,fun _ a => a.symm ▸ ⟨q,found,test⟩⟩

theorem recursive (h : checked g mode k) : Assured g k := by
  obtain ⟨head,all⟩ := checked_iff.mp h
  refine ⟨(· ∈ ScalarInputs.forwardingPlan g k),head,fun j active => ?_⟩
  obtain ⟨q,proc,ok⟩ := all j active
  exact ⟨q,proc,ok.accepts⟩

theorem obligations (ok : ScalarInputs.acceptsReadOnly g q i) (lookup : g.findProc? n = some q) : Assured g (n,i) := by
  have key : q.decl.name = n := by
    rw [Checked.findProc?_eq] at lookup
    exact eq_of_beq (List.find?_some (p := fun v : CheckedProc => v.decl.name == n) lookup)
  rw [examined,Decision] at ok
  split at ok
  · rename_i w e
    apply one lookup
    rw [Accepts,e]
    exact .inr ⟨w,e,ok⟩
  · rename_i w _ e
    apply one lookup
    rw [Accepts,e]
    exact .inl ok
  · rename_i e
    rw [key] at ok
    rcases ok with d|r|r
    · apply one lookup
      rw [Accepts,e]
      exact ⟨d.2.1,fun _ m => direct_permits (d.2.2 _ m)⟩
    · exact recursive r
    · exact recursive r

end ViveProofs.Inputs.Scalar
