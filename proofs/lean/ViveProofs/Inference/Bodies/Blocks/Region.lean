-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Blocks.Frames

/-! An enclosed action shares its equations with the parent.
    It contributes the value and requirements of the nested
    derivation, restoring the saved lexical or loop frame. -/
namespace ViveProofs.Inference.Bodies.Blocks
open Vive.Surface Vive.Surface.Elaboration Unification

namespace Layer

def frame (l : Layer) (from_ : γ → World) (input : γ → δ) (spec : Rule δ (α × World)) : Rule γ (α × World) :=
  fun w out ds => ∃ v, spec (input w) (out.1,v) ds ∧ out.2 = l.leave (from_ w) v

abbrev wrapped (l : Layer) (spec : Rule World (α × World)) := l.frame id l.enter spec

abbrev carrying (l : Layer) (spec : Rule (World × Ty) (α × World)) :=
  l.frame Prod.fst (fun g => (l.enter g.1,g.2)) spec

private def begin_ (l : Layer) (act : Solve α) : Solve α := fun q => act (l.push q)
private def resume_ (l : Layer) (q : Problem) (val : α) : Solve α := fun z => .ok val (l.pop q z)

private def exit (l : Layer) (from_ : γ → World) (g : γ × (α × World)) := (g.2.1,l.leave (from_ g.1) g.2.2)

private theorem combine (l : Layer) (rule : Rule δ (α × World)) (from_ : γ → World) (input : γ → δ) :
    Rule.then (fun g => rule (input g)) (Rule.value (l.exit from_)) = l.frame from_ input rule := by
  funext w out ds
  apply propext
  constructor
  · rintro ⟨⟨x,v⟩,_,_,h,⟨rfl,rfl⟩,rfl⟩
    rw [List.append_nil]
    exact ⟨v,h,rfl⟩
  · rintro ⟨v,h,eq⟩
    exact ⟨(out.1,v),ds,[],h,⟨Prod.ext rfl eq,rfl⟩,by simp⟩

theorem run {from_ : γ → World} {input : γ → δ} {read : Assignment → γ} (l : Layer) (ctx : Context allowed q)
    (has : Captures q.store.size read) (base : ∀ σ, from_ (read σ) = world q σ)
    (h : Tracks (l.push q) (input ∘ read) rule act) : Tracks q read (l.frame from_ input rule) (l.region act) := by
  let entry : Rule γ _ := fun w => rule (input w)
  have inner : Tracks (l.push q) read entry act := h.congr fun _ _ _ => Iff.rfl
  have fst : Tracks q read entry (l.begin_ act) :=
    inner.enter (l.push_state ctx.ready) (by rw [pushed]; exact fun _ m => m)
  have result := Tracks.bind (next := l.resume_ q) (after := Rule.value (l.exit from_)) has fst (by
    intro val z cs next
    exact Tracks.value (ctx.after next) rfl (l.pop_state ctx.ready next)
      (by rw [popped]; exact fun _ m => m) (by intro σ; simp [exit,base,l.pop_world next σ]))
  unfold entry at result
  rw [combine] at result
  exact result

theorem encases (l : Layer) (ctx : Context allowed q)
    (h : Tracks (l.push q) (world (l.push q)) rule act) : Tracks q (world q) (l.wrapped rule) (l.region act) :=
  run l ctx ctx.captures (fun _ => rfl) (h.congr (by simp [push_world]))

theorem carries (l : Layer) (ctx : Context allowed q) (bound : v < q.store.size)
    (h : Tracks (l.push q) (against (l.push q) v) rule act) : Tracks q (against q v) (l.carrying rule) (l.region act) :=
  run l ctx ((basis allowed).captureType ctx bound) (fun _ => rfl)
    (h.congr (by simp [push_world,against,Basis.withType,basis]))

end Layer

end ViveProofs.Inference.Bodies.Blocks
