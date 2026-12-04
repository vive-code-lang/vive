-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Types.Inputs
import ViveProofs.Effects.Package.Projection

/-! A forward removes precisely the inputs it binds by lexical label.
    Each surviving input retains its position relative to the others,
    its mode, and the physical type supplied by the defining module. -/
namespace ViveProofs.Effects.Package.Types
open Vive.Surface Vive.Surface.Package
open ViveProofs.Surface.Rewrite (Paired Ordered)

def labels (r : ForwardTarget) := r.bindings.toList.map (·.1.text)

def remaining (used : List String) (xs : Array Input) := xs.filter fun x => !used.contains x.label

theorem remaining_empty (xs : Array Input) : remaining [] xs = xs := by simp [remaining]

theorem remaining_append (xs : Array Input) (outer inner) :
    remaining outer (remaining inner xs) = remaining (outer ++ inner) xs := by
  apply Array.toList_inj.mp
  simp only [remaining,Array.toList_filter,List.filter_filter]
  congr 1
  funext x
  have both : (outer ++ inner).contains x.label = (outer.contains x.label || inner.contains x.label) := by
    apply Bool.eq_iff_iff.mpr
    simp
  rw [both,Bool.not_or]

private theorem select {xs : List α} {ys : List β} {r : α → β → Prop} {left : α → Bool} {right : β → Bool}
    (agree : ∀ p q, r p q → left p = right q) (same : Ordered r xs ys) :
    Ordered r (xs.filter left) (ys.filter right) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [Ordered] at *
  | cons p ps ih =>
    cases ys with
    | nil => simp [Ordered] at same
    | cons q qs =>
      obtain ⟨match_,tail⟩ := Ordered.cons.mp same
      have eq := agree p q match_
      by_cases keep_ : right q
      · simp only [List.filter_cons,eq,keep_,↓reduceIte]
        exact Ordered.cons.mpr ⟨match_,ih tail⟩
      · simpa [List.filter_cons,eq,keep_] using ih tail

theorem filtered {read : ParamDecl → Input → Prop} (h : Paired read (f : Member).params xs)
    (label : ∀ p x, read p x → p.name.text = x.label) :
    Paired read (available r f) (remaining (labels r) xs) := by
  have pair : Ordered read (available r f).toList (remaining (labels r) xs).toList := by
    simp only [available,remaining,Array.toList_filter]
    apply select ?_ h.lists
    intro p x pos
    change (!(labels r).contains p.name.text) = !(labels r).contains x.label
    rw [label _ _ pos]
  simpa using pair.arrays

theorem selected (h : Paired (Position s m) (f : Member).params xs) :
    Paired (Position s m) (available r f) (remaining (labels r) xs) :=
  filtered h (fun _ _ pos => pos.label)

theorem forwarded (src : Position s r.owner p x) (arg : Argument s m r p q)
    (coh : Coherent s) (owner : Known s r.owner) (local_ : Known s m) : Position s m q x := by
  obtain ⟨ref,eq,t⟩ := src.typed
  obtain ⟨out,step,rfl⟩ := arg
  rw [eq] at step
  exact ⟨src.label,src.mode,out,rfl,t.moved coh owner local_ step⟩

theorem projected (h : Projection s m d r source out) (coh : Coherent s) (sender : Known s r.owner)
    (receiver : Known s m) (sig : Contract s r.owner source xs ret) :
    Contract s m out (remaining (labels r) xs) ret := by
  obtain ⟨size,args⟩ := selected (r := r) sig.inputs
  refine ⟨⟨h.arguments.1.symm.trans size,?_⟩,sig.result.moved coh sender receiver h.result⟩
  intro i a b
  have old : i < (available r source).size := size.symm ▸ b
  exact forwarded (args i old b) (h.arguments.2 i old a) coh sender receiver

end ViveProofs.Effects.Package.Types
