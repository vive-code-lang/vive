-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Term

/-! The selection step determines every converted input.
    Two different targets on the same open source type
    make selection impossible. An existing common type
    takes priority over either target. -/
namespace ViveProofs.Inference.Bodies.Conversions
open Vive.Surface Vive.Surface.Elaboration Unification

theorem Selects.same {i : Nat} (p : possible_ a) (q : possible_ b) (hs : Selects possible_ a) (ks : Selects possible_ b)
    (hit : a[i]? = some (t,d)) (other : b[i]? = some (u,d)) : t = u := by
  classical
  by_cases e : Open possible_ i
  · exact (hs _ _ _ hit e).trans (ks _ _ _ other e).symm
  · obtain ⟨v,all⟩ := Classical.not_not.mp e
    have equal := (all _ p).trans (all _ q).symm
    simpa [hit,other] using equal

theorem Selects.exact (p : possible_ a) (q : possible_ b) (hs : Selects possible_ a) (ks : Selects possible_ b)
    (dest : a.map Prod.snd = b.map Prod.snd) : a = b := by
  have sizes : a.length = b.length := by simpa using congrArg List.length dest
  apply List.ext_getElem sizes
  intro i h k
  have hd := congrArg (fun xs : List Ty => xs[i]?) dest
  have eq : a[i].2 = b[i].2 := by simpa [h,k] using hd
  have orig : a[i]? = some (a[i].1,a[i].2) := by simp [h]
  have hit : b[i]? = some (b[i].1,a[i].2) := by simp [k,eq]
  exact Prod.ext (Selects.same p q hs ks orig hit) eq

theorem destinations (ps : Suggestions) (σ) : (hints ps σ).map Prod.snd = ps.map Prod.snd := by
  simp [hints,read,Function.comp_def]

theorem Issued.unique {spec : Policy γ β} (h : Issued r q ctx spec x z cs hs phase)
    (p : possible (Inference.Alternatives q ctx) spec a) (k : possible (Inference.Alternatives q ctx) spec b)
    (fst : Selects (possible (Inference.Alternatives q ctx) spec) a)
    (snd : Selects (possible (Inference.Alternatives q ctx) spec) b) : a = b := by
  apply Selects.exact p k fst snd
  rw [h.alternatives] at p k
  obtain ⟨σ,_,rfl⟩ := p
  obtain ⟨τ,_,rfl⟩ := k
  rw [destinations,destinations]

structure Conflict (poss : Hints → Prop) (i j : Nat) (t u : Ty) : Prop where
  unequal : t ≠ u
  open_ : Open poss i
  shared : ∀ hs, poss hs → ∃ v, hs[i]? = some (v,t) ∧ hs[j]? = some (v,u)

theorem Conflict.rejects (c : Conflict poss i j t u) (p : poss hs) : ¬Selects poss hs := by
  have open_ : Open poss j := by
    rintro ⟨ty,fixed⟩
    apply c.open_
    refine ⟨ty,fun xs h => ?_⟩
    obtain ⟨_,h1,h2⟩ := c.shared xs h
    simpa [h1,h2] using fixed xs h
  obtain ⟨_,one,two⟩ := c.shared hs p
  exact fun sel => c.unequal ((sel _ _ _ one c.open_).symm.trans (sel _ _ _ two open_))

theorem Conflict.impossible {spec : Policy γ β} (c : Conflict (possible prior spec) i j t u) : ¬Principal prior spec env ty := by
  rintro ⟨_,⟨⟨g,p,hs,src,sel⟩,_⟩,_⟩
  exact c.rejects ⟨g,ty,_,p,src⟩ sel

theorem rejects (shape : Term (allowed q) e) (ready : Ready q) (allocated : Allocated q) (init : FreshBody q)
    (c : Conflict (possible (Inference.Alternatives q (world q)) (spec (target q) e q.path)) i j t u) :
    ¬Returns (inferValue e q) ty := fun h => c.impossible ((infer_iff shape ready allocated init).mp h)

theorem unique (shape : Term (allowed q) e) (ready : Ready q) (allocated : Allocated q)
    (p : possible (Inference.Alternatives q (world q)) (spec (target q) e q.path) a)
    (k : possible (Inference.Alternatives q (world q)) (spec (target q) e q.path) b)
    (fst : Selects (possible (Inference.Alternatives q (world q)) (spec (target q) e q.path)) a)
    (snd : Selects (possible (Inference.Alternatives q (world q)) (spec (target q) e q.path)) b) : a = b := by
  have h := generates shape ready allocated
  cases run : expression e none q <;> rw [run] at h
  · obtain ⟨_,_,made⟩ := h
    exact made.unique p k fst snd
  · obtain ⟨_,_,_,⟨σ,m,rfl⟩,arg⟩ := p
    exact (h σ _ _ m arg).elim

end ViveProofs.Inference.Bodies.Conversions
