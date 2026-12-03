-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Worker
import ViveProofs.Renderer.Motion.Batch
import ViveProofs.Renderer.Scope.Frames
import ViveProofs.Renderer.Peeling.Transfer

/-! Fresh private objects are allocated with their declared type.
    C argument conversion produces an initialized canonical word
    for every by-value uint64_t formal on successful entry. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
open Vive.C.Scalar.Scoped (frame)
variable {h c : Worker} {s : Store} {site : Invocation}

abbrev Inputs (w : Worker) (xs : List Int) :=
  ∀ i, Input w i → ∃ v : UInt64, xs[i]? = some (v.toNat : Int)

abbrev Start (p : Pair h c offer) (s : Store) := Ready p.plan.keys (p.plan.need h.entry) h.address s

theorem hidden (p : Pair h c offer) : Hidden (frame h c) p.plan.keys := fun _ hp => (p.initial.1 _ hp).2

private theorem fresh (slot : Private h c i) (xs : List Int) : Reserved (h.storage xs) i := by
  obtain ⟨v,read,ty⟩ := Option.map_eq_some'.mp slot.1
  exact ⟨xs[i]?,by simp [Worker.storage,read,ty]⟩

private theorem formal (arg : Input h i) :
    ∃ hi : i < h.params.length, h.params[i].ty = .u64 ∧ h.params[i].pointer = false := by
  obtain ⟨v,read,eq⟩ := Option.map_eq_some'.mp arg
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp read
  exact ⟨hi,Prod.mk.inj eq⟩

private theorem started (p : Pair h c offer) (space : ∀ i, Private h c i → Reserved s i)
    (formals : ∀ i, Input h i → ∃ v, s i = some (cell v)) : Start p s := by
  refine ⟨fun _ hp => space _ (p.initial.1 _ hp),fun _ hp => formals _ (p.initial.2.2 _ hp),?_⟩
  rw [p.initial.2.1]
  simp

theorem allocated (p : Pair h c offer) (valid : Inputs h xs) : Start p (h.storage xs) := by
  apply started p (fun _ slot => fresh slot _)
  intro i key
  obtain ⟨v,at_⟩ := valid i key
  obtain ⟨hi,ty,_⟩ := formal key
  exact ⟨v,by simp [Worker.storage,Worker.vars,List.getElem?_append_left hi,hi,ty,at_,cell]⟩

private theorem passing {x : Actual} {d : Variable} (ty : d.ty = .u64) (plain : d.pointer = false)
    (sent : x.pass d a s = some obj) : ∃ v, obj = cell v := by
  cases ptr : x.pointer <;> simp [Actual.pass,ty,plain,ptr,guard,Option.bind_eq_some] at sent
  obtain ⟨_,_,raw,_,rfl⟩ := sent
  exact ⟨Vive.Core.intWord raw,by rw [u64_convert]; rfl⟩

theorem received (p : Pair h c offer) (got : site.enter h.params (h.storage []) a s = some child) :
    Start p child := by
  have transfer := Peeling.transfer got
  apply started p
  · intro i hp
    have outside : h.params.length ≤ i := by
      by_cases no : h.params.length ≤ i
      · exact no
      have val := Scoped.parameter (h := h) (c := c) i (by rw [←p.extends_.1]; omega)
      rw [hp.2] at val
      contradiction
    unfold Reserved
    rw [transfer.local_ _ outside]
    exact fresh hp []
  · intro i hp
    obtain ⟨hi,ty,plain⟩ := formal hp
    obtain ⟨obj,placed,pass⟩ := transfer.argument i hi
    obtain ⟨v,rfl⟩ := passing ty plain pass
    exact ⟨v,placed⟩

end ViveProofs.Renderer.Motion
