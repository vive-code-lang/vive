-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Plan

/-! Word and descriptor permissions are published by the ABI. At
    a local worker, every retained position except a shared reference
    has one of these two instruction-level justifications. -/
namespace ViveProofs.Inputs
open Vive.Core

theorem Kind.accepted (k : Kind) (d : Distinct g) (read : g.findProc? n = some q) :
    k.allow g (n,i) ↔ k.accepts q (k.allow g) i := by
  rw [k.allowed]
  constructor
  · rintro ⟨b,m,name,ready⟩
    have eq := d.find.mpr ⟨m,name⟩
    cases Option.some.inj (eq.symm.trans read)
    exact ready
  · exact fun a => ⟨q,(d.find.mp read).1,(d.find.mp read).2,a⟩

theorem Kind.supplied (k : Kind) (eligible : k.initial q i) (linked : q.decl.nativeLeaf = some (.linked w)) :
    i ∈ w.retained := by
  obtain ⟨s,_,accept⟩ := eligible
  cases k
  · exact accept.2.2.2.2 w linked
  · have h := accept.2
    simp [ScalarInputs.eligible,Foreign.retainedInput,Foreign.inputSubset?,linked] at h
    exact h.1.1

theorem Kind.published (k : Kind) (m : k.allow g (n,i)) : Retained g n i := by
  obtain ⟨q,mem,eq,ok⟩ := k.allowed.mp m
  refine ⟨q,mem,eq,?_⟩
  unfold Contract
  split
  · rename_i w l
    exact k.supplied ok.1 l
  · rw [eq]
    cases k
    · exact .inr (.inr m)
    · exact .inr (.inl m)

def NonRef (q : CheckedProc) (i : Nat) :=
  ∀ s, q.decl.args[i]? = some s → ∀ t, s.ty ≠ .ref t

theorem NonRef.excludes (m : NonRef q i) : ¬HoldsRef q i := by
  rintro ⟨s,pos,_,_,t,e⟩
  exact m s pos t e

def Owned (q : CheckedProc) := ∀ w, q.decl.nativeLeaf ≠ some (.linked w)

theorem Contract.value (ok : Contract g q i) (owned : Owned q) (pos : ¬HoldsRef q i) :
    ∃ k : Kind, k.allow g (q.decl.name,i) := by
  unfold Contract at ok
  split at ok
  · rename_i w h
    exact (owned w h).elim
  rcases ok with a | a | a
  · contradiction
  · exact ⟨.word,a⟩
  · exact ⟨.descriptor,a⟩

end ViveProofs.Inputs
