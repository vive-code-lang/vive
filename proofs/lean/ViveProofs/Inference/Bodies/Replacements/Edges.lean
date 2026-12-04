-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Replacement.Actions
import ViveProofs.Inference.Discovery.Replacement.Finish

/-! An open write records an equality under the procedure
    that produced it. The trial equates all the recorded
    pairs; a single procedure relies only on its own pairs. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (Data Snapshot deferredEdges)
open Discovery.Replacement (Edge equations agrees remember)
open Discovery (fits width)

def edges (q : Data) (i : Nat) := q.deferred.getD i []

private theorem gathered (ps : List (Nat × List Edge)) (xs : List Edge) (v : Edge) :
    v ∈ ps.foldl (fun r a => a.2 ++ r) xs ↔ v ∈ xs ∨ ∃ a ∈ ps, v ∈ a.2 := by
  induction ps generalizing xs with
  | nil => simp
  | cons p ps ih => simp only [List.foldl_cons,ih,List.mem_append,List.mem_cons,or_and_right,exists_or,exists_eq_left,or_assoc,or_left_comm,or_comm]

theorem member (q : Data) (v : Edge) : v ∈ deferredEdges q ↔ ∃ i, v ∈ edges q i := by
  unfold deferredEdges
  rw [Std.HashMap.fold_eq_foldl_toList,gathered]
  simp only [List.not_mem_nil,false_or]
  constructor
  · rintro ⟨⟨i,es⟩,seen,mem⟩
    have eq := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp seen
    exact ⟨i,by simpa [edges,Std.HashMap.getD_eq_getD_getElem?,eq] using mem⟩
  · rintro ⟨i,mem⟩
    cases val : q.deferred[i]? with
    | none => simp [edges,Std.HashMap.getD_eq_getD_getElem?,val] at mem
    | some es =>
      exact ⟨(i,es),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr val,by simpa [edges,Std.HashMap.getD_eq_getD_getElem?,val] using mem⟩

def BoundedEdges (q : Data) := ∀ i, Discovery.Replacement.Scoped (width q) (edges q i)

theorem BoundedEdges.all (h : BoundedEdges q) : Discovery.Replacement.Scoped (width q) (deferredEdges q) := by
  intro x mem; obtain ⟨i,hit⟩ := (member q x).mp mem; exact h i x hit

def Holds (q : Data) (i : Nat) (σ : Assignment) := equations (edges q i) σ
def Supported (q : Data) (i : Nat) (σ : Assignment) := fits q σ ∧ Holds q i σ
def Satisfied (q : Data) (σ : Assignment) := fits q σ ∧ ∀ i, Holds q i σ

theorem Satisfied.supports (h : Satisfied q σ) (i) : Supported q i σ := ⟨h.1,h.2 i⟩

theorem satisfied_iff (q : Data) (σ : Assignment) :
    Satisfied q σ ↔ Discovery.Replacement.joint q.forest (deferredEdges q) σ := by
  apply and_congr_right
  intro _
  constructor
  · intro h x mem; obtain ⟨i,hit⟩ := (member q x).mp mem; exact h i x hit
  · intro h i x mem; exact h x ((member q x).mpr ⟨i,mem⟩)

theorem Holds.extend (h : Holds q i σ) (b : BoundedEdges q) (same : AgreesOn (width q) σ τ) : Holds q i τ := by
  intro x m
  obtain ⟨l,r⟩ := b i x m
  unfold agrees
  rw [same x.1 l,same x.2 r]
  exact h x m

def current (q : Snapshot old) := q.pending.queue.current

theorem remembered (q : Snapshot old) (a b i : Nat) :
    edges (remember q a b) i = if current q = i then (a,b) :: edges q i else edges q i := by
  by_cases e : q.pending.queue.current = i <;>
    simp [remember,edges,current,Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_alter,e]

end ViveProofs.Inference.Bodies.Replacements
