-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Scalar.Decision
import Vive.Core.Check.Sharing.ReadPlan

/-! A successful language-level read-only decision justifies a
    preservation obligation at every relevant input position.
    A linked provider must grant the read at that position. -/
namespace ViveProofs.Inputs.Scalar
open Vive.Core

def Promise (d : Proc) (i : Nat) :=
  match d.nativeLeaf with
  | some (.linked w) => i ∈ w.readOnly
  | _ => Foreign.retainedInput d i = true

def Accepts (q : CheckedProc) (i : Nat) (active : Available) :=
  if q.decl.nativeLeaf.isSome then Promise q.decl i else Body q i active

def Obligations (g : Checked) (active : Available) :=
  ∀ e, active e → ∃ q, g.findProc? e.1 = some q ∧ Accepts q e.2 active

def Assured (g : Checked) (r : ScalarInputs.Formal) := ∃ active, active r ∧ Obligations g active

private theorem direct_permits {i ins} (safe : ScalarInputs.keeps i ins) : Kind.word.permits d a i ins := by
  unfold Kind.permits
  split
  · rename_i n ts args w yes no
    intro j m
    have h := List.mem_of_getElem? m
    simp [ScalarInputs.keeps,ScalarInputs.untouched,h] at safe
  · exact ScalarInputs.direct_keeps safe
  · trivial

theorem Check.accepts (h : Check grants q i active) : Accepts q i active := by
  unfold Accepts
  by_cases native : q.decl.nativeLeaf.isSome
  · rw [if_pos native]
    have ordinary (r : Body q i active) : Promise q.decl i := by
      have kept := r.1
      rw [ScalarInputs.eligible,if_pos native,Bool.and_eq_true] at kept
      unfold Promise
      split
      · rename_i w e
        simpa [ScalarInputs.linkedReads?,e] using kept.2
      · exact kept.1
    unfold Check at h
    split at h
    · exact ordinary h
    · rename_i w source
      split at h
      · simpa [Promise,(provider_iff _).mp source] using h
      · exact ordinary h
  · rw [if_neg native]
    have e : q.decl.nativeLeaf = none := by cases eq : q.decl.nativeLeaf <;> simp_all
    simpa [Check,provider?,e] using h

theorem Obligations.body (h : Obligations g active) (member : active (n,i)) (found : g.findProc? n = some q) :
    Accepts q i active := by
  obtain ⟨_,hit,a⟩ := h _ member
  cases Option.some.inj (hit.symm.trans found)
  exact a

/-- Each linked input reached by the proof has its own published read grant. -/
theorem Obligations.linked (h : Obligations g active) (member : active (n,i))
    (found : g.findProc? n = some q) (leaf : q.decl.nativeLeaf = some (.linked w)) :
    i ∈ w.readOnly := by
  simpa [Accepts,Promise,leaf] using h.body member found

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
    simpa [Accepts,Promise,e] using ok
  · rename_i w other e
    apply one lookup
    cases w <;> simp_all [Accepts,Promise]
  · rename_i e
    rw [key] at ok
    rcases ok with d|r|r
    · apply one lookup
      rw [Accepts,e]
      exact ⟨d.2.1,fun _ m => direct_permits (d.2.2 _ m)⟩
    · exact recursive r
    · exact recursive r

end ViveProofs.Inputs.Scalar
