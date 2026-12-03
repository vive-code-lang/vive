-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.Collect

/-! Reconstruct a source-ordered event list from a reader that
    publishes some events and updates auxiliary state for the rest. -/
namespace ViveProofs.Parser.Modules
open Vive.Surface (Cursor Parse Token)
open Vive.Surface.Parser (collect)
open Declarations (Series Collected Updates collect_iff)
variable {α β γ : Type}

structure Interpretation (more : Cursor → Prop) (step : β → Parse (Option α × β))
    (valid : β → Cursor → Prop) (rule : Cursor → γ → Cursor → Prop)
    (publish : γ → Option α) (link : β → γ → β → Prop) : Prop where
  one : ∀ {a s v b t}, valid a s → more s →
    (Reads (step a) s (v,b) t ↔ ∃ x, rule s x t ∧ publish x = v ∧ link a x b)
  next : ∀ {a s x b t}, valid a s → rule s x t → link a x b → valid b t

private theorem events (ok : Interpretation more step valid rule publish link) (init : valid a s)
    (h : Collected more (fun q => Reads (step q)) a s out b t) :
    ∃ xs, Series more rule s xs t ∧ xs.filterMap publish = out ∧ Updates link a xs b := by
  induction h with
  | stop no => exact ⟨[],.stop no,rfl,.nil⟩
  | visible yes first _ ih | hidden yes first _ ih =>
    obtain ⟨x,rule_,shown,connected⟩ := (ok.one init yes).mp first
    obtain ⟨xs,tail,items,links⟩ := ih (ok.next init rule_ connected)
    exact ⟨_,.next yes rule_ tail,by simp [shown,items],.cons connected links⟩

private theorem run (ok : Interpretation more step valid rule publish link) (init : valid a s)
    (h : Series more rule s xs t) (links : Updates link a xs b) :
    Collected more (fun q => Reads (step q)) a s (xs.filterMap publish) b t := by
  induction h generalizing a with
  | stop no => cases links; exact .stop no
  | @next s x u xs t yes first _ ih =>
    cases links with
    | cons edge rest =>
      have tail := ih (ok.next init first edge) rest
      have head := (ok.one init yes).mpr ⟨x,first,rfl,edge⟩
      cases e : publish x <;> simp [e] at head ⊢
      · exact .hidden yes head tail
      · exact .visible yes head tail

theorem trace_iff {more : Token → Bool} (ok : Interpretation (fun s => more (token s)) step valid rule publish link)
    (init : valid a s) :
    Reads (collect more a step) s (out,b) t ↔
      ∃ xs, Series (fun s => more (token s)) rule s xs t ∧ xs.filterMap publish = out.toList ∧ Updates link a xs b := by
  rw [collect_iff]
  refine ⟨events ok init,?_⟩
  rintro ⟨xs,tree,e,states⟩
  rw [←e]
  exact run ok init tree states

end ViveProofs.Parser.Modules
