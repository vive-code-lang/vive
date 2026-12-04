-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Output.ReadOnly

/-! A query resolves designated type cells after solving.
    It succeeds exactly when every model of the store
    agrees on those cells. Its result can then be read
    from any one model. -/
namespace ViveProofs.Inference.Bodies.Finalization
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Parser (Reads reads_bind reads_map)
open ViveProofs.Effects.Generation (Relates)
open Output (ReadOnly ChecksOnly)

def Fixed (q : Problem) (σ : Assignment) (i : Var) := ∀ τ, Model q.store τ → τ i = σ i

def Agrees (q : Problem) (σ : Assignment) (vs : List Var) := ∀ i ∈ vs, Fixed q σ i

theorem unchanged (h : ReadOnly q z) : Agrees z σ vs ↔ Agrees q σ vs := by
  unfold Agrees Fixed
  rw [h.models]

theorem append : Agrees q σ (xs ++ ys) ↔ Agrees q σ xs ∧ Agrees q σ ys := List.forall_mem_append

structure Query (action : Solve α) (vars : List Var) (answer : Assignment → α) : Prop where
  same : ChecksOnly action
  result : ∀ {q σ}, Model q.store σ → ∀ x, (∃ z, Reads action q x z) ↔ Agrees q σ vars ∧ x = answer σ

namespace Query

theorem pure (a : α) : Query (pure a) [] (fun _ => a) := ⟨Relates.pure a,by simp [Agrees,eq_comm]⟩

theorem known (site i msg) : Query (Elaboration.known site i msg) [i] (· i) := by
  refine ⟨Output.known_step ..,?_⟩
  intro q σ m ty
  rw [(Persistence.Decides.known site i msg).answer]
  have view : (Persistence.facts q).type i = some ty ↔ ∀ τ, Model q.store τ → τ i = ty := Unification.known_iff ..
  rw [view]
  simp only [Agrees,List.mem_singleton,forall_eq]
  constructor
  · intro k
    exact ⟨fun τ f => (k τ f).trans (k σ m).symm,(k σ m).symm⟩
  · rintro ⟨h,rfl⟩
    exact h

theorem bind {b : α → Solve β} {v : α → Assignment → β} (h : Query a xs u)
    (k : ∀ y, Query (b y) ys (v y)) : Query (a >>= b) (xs ++ ys) (fun σ => v (u σ) σ) := by
  refine ⟨Relates.bind h.same fun x => (k x).same,?_⟩
  intro q σ model w
  rw [append]
  constructor
  · rintro ⟨z,ok⟩
    obtain ⟨y,r,one,two⟩ := (reads_bind ..).mp ok
    obtain ⟨left,rfl⟩ := (h.result model _).mp ⟨r,one⟩
    have p := h.same.success one
    obtain ⟨right,x⟩ := ((k _).result (p.models.symm ▸ model) _).mp ⟨z,two⟩
    exact ⟨⟨left,(unchanged p).mp right⟩,x⟩
  · rintro ⟨⟨left,right⟩,rfl⟩
    obtain ⟨r,one⟩ := (h.result model _).mpr ⟨left,rfl⟩
    have p := h.same.success one
    obtain ⟨z,two⟩ := ((k (u σ)).result (p.models.symm ▸ model) _).mpr ⟨(unchanged p).mpr right,rfl⟩
    exact ⟨z,(reads_bind ..).mpr ⟨_,r,one,two⟩⟩

theorem map {act : Solve α} (h : Query act xs u) (f : α → β) : Query (f <$> act) xs (fun σ => f (u σ)) := by
  have b := h.bind (fun x => Query.pure (f x))
  simpa only [bind_pure_comp,List.append_nil] using b

end Query

end ViveProofs.Inference.Bodies.Finalization
