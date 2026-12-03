-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Group.Joint

/-! The solution set for shared positions is independent of body
    traversal order. The entering table and entry policies are
    fixed, and the ordered diagnostics belong to each traversal. -/
namespace ViveProofs.Inference.Bodies.Group
open Vive.Surface Vive.Surface.Elaboration Unification

def Compatible (q : Problem) (work : Array Work) (w : World) :=
  Alternatives q (world q) w ∧ ∀ a ∈ work, ∃ ds, Procedure q.env q.binder? a w ds

private theorem all (xs : List Work) :
    (∃ ds, Joint env b w xs ds) ↔ ∀ a ∈ xs, ∃ ds, Procedure env b a w ds := by
  induction xs with
  | nil => simp [empty]
  | cons y ys ih =>
    rw [List.forall_mem_cons,←ih]
    constructor
    · rintro ⟨ds,h⟩
      obtain ⟨_,_,x,y,_⟩ := next.mp h
      exact ⟨⟨_,x⟩,⟨_,y⟩⟩
    · rintro ⟨⟨_,x⟩,⟨_,y⟩⟩; exact ⟨_,.next x y⟩

theorem compatible (work : Array Work) : Compatible q work w ↔ ∃ ds, Solution q (language q work.toList) w () ds := by
  simp [Compatible,Solution,language,exists_and_left,all]

def EqualMembers (ws vs : Array Work) := ∀ w, w ∈ ws ↔ w ∈ vs

theorem reorder (same : EqualMembers ws vs) : Compatible q ws = Compatible q vs := by
  funext w
  unfold EqualMembers at same
  simp only [Compatible,same]

theorem Profile.reorder (h : Profile allowed q ws) (eq : EqualMembers ws vs) : Profile allowed q vs :=
  ⟨h.start,fun w mem => h.rows w ((eq w).mpr mem)⟩

theorem generation_order (spec : Profile allowed q ws) (same : EqualMembers ws vs) :
    (∃ rows z, ws.mapM infer q = .ok rows z) ↔ ∃ rows z, vs.mapM infer q = .ok rows z := by
  rw [consistent spec,consistent (spec.reorder same)]
  unfold EqualMembers at same
  simp only [exists_and_left,all,Array.mem_toList,same]

theorem determines (work : Array Work) :
    Determines q (language q work.toList) project ty ↔ ∀ w, Compatible q work w → project w = some ty := by
  constructor
  · intro h w valid
    obtain ⟨_,sol⟩ := (compatible work).mp valid
    exact h w _ _ sol
  · rintro h w ⟨⟩ ds found
    exact h w ((compatible work).mpr ⟨ds,found⟩)

private theorem answer_order {ws vs : Array Work} (spec : Answers q (language q ws.toList) a i project)
    (other : Answers q (language q vs.toList) b i project) (same : EqualMembers ws vs) :
    (a.store.typeOf i).1 = (b.store.typeOf i).1 := by
  apply Option.ext
  intro ty
  change _ = some ty ↔ _ = some ty
  rw [spec.known,other.known,determines,determines,reorder same]

def SameAnswers (q a b : Problem) := ∀ (name : String) (sig : Signature), q.signatures[name]? = some sig →
  (a.store.typeOf sig.result).1 = (b.store.typeOf sig.result).1 ∧
  ∀ f ∈ sig.params, (a.store.typeOf f.2.1).1 = (b.store.typeOf f.2.1).1

theorem signature_order {ws vs : Array Work} (x : SignatureAnswers q (language q ws.toList) a)
    (y : SignatureAnswers q (language q vs.toList) b) (same : EqualMembers ws vs) : SameAnswers q a b := by
  intro name sig found
  refine ⟨answer_order (x.results _ _ found) (y.results _ _ found) same,?_⟩
  intro f mem
  obtain ⟨i,hit⟩ := Array.mem_iff_getElem?.mp mem
  exact answer_order (x.parameters _ _ _ _ found hit) (y.parameters _ _ _ _ found hit) same

theorem order (spec : Profile allowed q ws) (same : EqualMembers ws vs)
    (run : ws.mapM infer q = .ok rows z) :
    ∃ rows' z', vs.mapM infer q = .ok rows' z' ∧ SameAnswers q z z' := by
  obtain ⟨rows',z',read⟩ := (generation_order spec same).mp ⟨_,_,run⟩
  exact ⟨rows',z',read,signature_order (parameters spec run) (parameters (spec.reorder same) read) same⟩

end ViveProofs.Inference.Bodies.Group
