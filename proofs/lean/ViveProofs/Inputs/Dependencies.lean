-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Plan

/-! A position contributes at most one rule to a worker's word or
    descriptor table. Its prerequisites are arguments of actual
    call instructions in the worker. -/
namespace ViveProofs.Inputs
open Vive.Core
open FormalPlan (Rules Edge)

def Functional (rs : Rules) := ∀ i vs ts, (i,vs) ∈ rs → (i,ts) ∈ rs → vs = ts

private theorem descriptors (q : CheckedProc) : Functional (ByteInputs.rules q) := by
  unfold ByteInputs.rules
  dsimp only
  split
  · simp [Functional]
  intro i vs ts a b
  have hit {xs : List Nat} {us : List Edge} (m : (i,us) ∈ xs.filterMap (fun j => (ByteInputs.collect j q.code.toList []).map (j,·))) :
      ByteInputs.collect i q.code.toList [] = some us := by
    obtain ⟨j,_,read⟩ := List.mem_filterMap.mp m
    obtain ⟨rs,run,eq⟩ := Option.map_eq_some.mp read
    cases eq
    exact run
  exact Option.some.inj ((hit a).symm.trans (hit b))

private theorem words (q : CheckedProc) : Functional (ScalarInputs.wordRules q) := by
  unfold ScalarInputs.wordRules
  dsimp only
  split
  · simp [Functional]
  intro i vs ts a b
  let xs := (q.code.foldl ScalarInputs.wordStep (ScalarInputs.initial q)).toList
  have hit {us : List Edge} (m : (i,us) ∈ xs.zipIdx.filterMap (fun (item,j) => item.map (j,·))) :
      xs[i]? = some (some us) := by
    obtain ⟨⟨item,j⟩,incl,read⟩ := List.mem_filterMap.mp m
    obtain ⟨rs,rfl,eq⟩ := Option.map_eq_some.mp read
    cases eq
    exact List.mk_mem_zipIdx_iff_getElem?.mp incl
  exact Option.some.inj (Option.some.inj ((hit a).symm.trans (hit b)))

theorem Kind.functional (k : Kind) : Functional (k.rules q) := by
  cases k with
  | word => exact words q
  | descriptor => exact descriptors q

theorem Kind.needs (k : Kind) (r : (i,vs) ∈ k.rules q) : Contains p vs ↔ k.accepts q p i := by
  rw [←k.offers]
  refine ⟨fun h => ⟨_,r,h⟩,?_⟩
  rintro ⟨xs,s,h⟩
  rw [k.functional _ _ _ r s]
  exact h

def Calls (q : CheckedProc) (n : String) := ∃ ts args ws y v, (.step (.call n ts args ws) y v : Instr) ∈ q.code.toList

def Sends (q : CheckedProc) (i : Nat) (j : Edge) :=
  ∃ ts args ws y v, (.step (.call j.1 ts args ws) y v : Instr) ∈ q.code.toList ∧ args[j.2]? = some i

private theorem forwarding {k : Kind} (ok : k.accepts q p i) (run : Sends q i j) : p j := by
  obtain ⟨_,_,_,_,_,m,a⟩ := run
  exact (ok.2 _ m _ a).1

private theorem total {k : Kind} (ok : k.accepts q p i) : k.accepts q (Sends q i) i := by
  refine ⟨ok.1,fun ins m => ?_⟩
  have h := ok.2 _ m
  unfold Kind.permits
  split
  · exact fun j use_ => ⟨⟨_,_,_,_,_,m,use_⟩,(h j use_).2⟩
  · cases k
    · rw [Kind.permits.eq_2] at h <;> assumption
    · rw [Kind.permits.eq_3] at h <;> assumption
  · exact trivial

theorem Kind.forwards (k : Kind) (r : (i,vs) ∈ k.rules q) : j ∈ vs ↔ Sends q i j := by
  have ok := (k.needs r (p := (· ∈ vs))).mp (fun _ m => m)
  exact ⟨(k.needs r).mpr (total ok) j,forwarding ok⟩

theorem Kind.called (k : Kind) (r : (i,vs) ∈ k.rules q) (m : j ∈ vs) : Calls q j.1 := by
  obtain ⟨_,_,_,_,_,op,_⟩ := (k.forwards r).mp m
  exact ⟨_,_,_,_,_,op⟩

end ViveProofs.Inputs
