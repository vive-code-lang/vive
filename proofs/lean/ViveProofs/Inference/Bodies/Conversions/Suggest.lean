-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Enter
import ViveProofs.Inference.Bodies.Conversions.Syntax
import ViveProofs.Inference.Bodies.Entry

/-! A converted operand contributes a logical suggestion at
    every occurrence. If its cell already has a fixed type,
    its suggestion is inert through the rest of inference. -/
namespace ViveProofs.Inference.Bodies.Conversions
open Vive.Surface Vive.Surface.Elaboration Unification

def offer (s : Site) (v : Var) (t : Ty) (q : Problem) : Problem :=
  {q with defaults := q.defaults.push (q.path,s,v,t)}

def requested (target : Ty) : Policy Ty Unit :=
  fun input out ds => out = ((),[(input,target)]) ∧ ds = []

private theorem exists_request (r : Moves q z []) (keep : ∀ σ, Model q.store σ → Model z.store σ)
    (n : v < q.store.size) (rec_ : Records q z [(v,t)]) :
    Describes (unchanged Unit) q (fun σ => σ v) (requested t) (.ok () z) := by
  refine ⟨[],[(v,t)],⟨r,⟨trivial,?_⟩,fun _ _ => ⟨rfl,rfl⟩,?_⟩,rec_⟩
  · simpa [Scoped,erase] using Nat.lt_of_lt_of_le n r.size
  · rintro σ _ _ h ⟨rfl,rfl⟩
    exact ⟨σ,keep σ h,AgreesOn.refl _ _,rfl,rfl⟩

theorem insert_request (s : Site) (h : Change q z []) (n : v < q.store.size)
    (same : ∀ σ, Model q.store σ → Model z.store σ) :
    Describes (unchanged Unit) q (fun σ => σ v) (requested t) (.ok () (offer s v t z)) := by
  have d : recorded (offer s v t z) = recorded q ++ [(v,t)] := by
    simp [recorded,offer,h.same.defaults]
  exact exists_request (z := offer s v t z) (erased (z := z) h) same n ⟨by rw [d]; exact fun _ x => x,fun _ mem _ => d.symm ▸ mem⟩

theorem skip_request (ready : Ready q) (h : Change q z []) (n : v < q.store.size)
    (same : ∀ σ, Model q.store σ → Model z.store σ) (run : typeOf v q = .ok (some known_) z) :
    Describes (unchanged Unit) q (fun σ => σ v) (requested t) (.ok () z) := by
  have hit := ((represents_model ready.valid).typeOf v known_).mp (same_type run)
  have d : recorded z = recorded q := by simp [recorded,h.same.defaults]
  apply exists_request (erased h) same n
  refine ⟨by rw [d]; exact List.subset_append_left ..,?_⟩
  intro p mem open_
  rcases List.mem_append.mp mem with f | f
  · exact d.symm ▸ f
  · cases List.mem_singleton.mp f
    exact (open_ ⟨known_,fun σ m => hit σ (h.preserves σ m)⟩).elim

def propose (s : Site) (v : Var) (ty : Ty) : Solve Unit := do
  let source ← typeOf v
  if source.isNone then modify (offer s v ty)

theorem proposal (ready : Ready q) (n : v < q.store.size) :
    Describes (unchanged Unit) q (fun σ => σ v) (requested t) (propose s v t q) := by
  obtain ⟨out,z,run,h,same,_⟩ := typeOf_stable ready v
  unfold propose
  change Describes _ _ _ _ (EStateM.bind (typeOf v) _ q)
  rw [EStateM.bind,run]
  cases out with
  | none => exact insert_request s h n same
  | some x => exact skip_request ready h n same run

end ViveProofs.Inference.Bodies.Conversions
