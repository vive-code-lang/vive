-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Pass.Visit

/-! Complete traversal of declaration-level input. The consuming
    intervals cover the physical file in order. The emitted source
    is the concatenation of all event payloads. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamilies StaticBlock)
open Vive.Surface.Frame.FamilyPass
open Vive.Surface.Frame.DeclarationFamily (Use)
open Vive.Core.Result (bind_ok)

namespace Pass

inductive Walk (path : String) (lines : Array String) (mask : Nat → Prop) (fs : DeclarationFamilies) :
    State → List Event → State → Prop
  | here : Walk path lines mask fs s [] s
  | next (live : s.pos < lines.size) (step : Step path lines mask fs s e t)
      (rest : Walk path lines mask fs t es u) : Walk path lines mask fs s (e::es) u

theorem Walk.forward (h : Walk path lines mask fs s es t) : s.pos ≤ t.pos := by
  induction h with
  | here => exact Nat.le_refl _
  | next live step _ ih => exact Nat.le_trans (Nat.le_of_lt (step.forward live).1) ih

theorem Walk.within (h : Walk path lines mask fs s es t) (live : s.pos ≤ lines.size) : t.pos ≤ lines.size := by
  induction h with
  | here => exact live
  | next here step _ ih => exact ih (step.forward here).2

theorem Walk.written (h : Walk path lines mask fs s es t) :
    t.output.rows.toList = s.output.rows.toList ++ es.flatMap Event.rows := by
  induction h with
  | here => simp
  | next _ step _ ih => rw [ih,step.written,List.append_assoc,List.flatMap_cons]

theorem Walk.expanded (h : Walk path lines mask fs s es t) :
    t.expanded = (s.expanded || es.any (·.cause.changed)) := by
  induction h with
  | here => simp
  | next _ step _ ih => rw [ih,step.expanded,List.any_cons,Bool.or_assoc]

theorem Walk.join (h : Walk path lines mask fs s xs t) (k : Walk path lines mask fs t ys u) :
    Walk path lines mask fs s (xs++ys) u := by
  induction h with
  | here => exact k
  | next live step _ ih => exact .next live step (ih k)

theorem Walk.cut (h : Walk path lines mask fs s es t) (shape : es = left ++ e :: right) :
    ∃ x y, Walk path lines mask fs s left x ∧ x.pos < lines.size ∧ Step path lines mask fs x e y ∧
      Walk path lines mask fs y right t := by
  induction left generalizing s es with
  | nil =>
    subst es
    cases h with | next a b c => exact ⟨_,_,.here,a,b,c⟩
  | cons r rs ih =>
    subst es
    cases h with
    | next a b c =>
      obtain ⟨x,y,w,m⟩ := ih c rfl
      exact ⟨x,y,.next a b w,m⟩

theorem Walk.resume (h : Walk path lines mask fs s es t) (ok : Collection.Mask hidden mask) :
    run path lines hidden fs s = run path lines hidden fs t := by
  induction h with
  | here => rfl
  | next live step _ ih => rw [run,if_pos live,step.run ok live]; exact ih

private theorem traversal (ok : Collection.Mask hidden mask) (h : run path lines hidden fs s = .ok t) :
    ∃ es, Walk path lines mask fs s es t ∧ lines.size ≤ t.pos := by
  rw [run] at h
  split at h
  next live =>
    obtain ⟨u,one,rest⟩ := bind_ok h
    obtain ⟨e,step⟩ := (visit_iff ok live).mp one
    have inc := step.forward live
    obtain ⟨es,walk,stop⟩ := traversal ok rest
    exact ⟨e::es,.next live step walk,stop⟩
  next done => cases h; exact ⟨[],.here,by omega⟩
termination_by lines.size-s.pos

theorem run_iff (ok : Collection.Mask hidden mask) (within : s.pos ≤ lines.size) :
    run path lines hidden fs s = .ok t ↔ ∃ es, Walk path lines mask fs s es t ∧ t.pos = lines.size := by
  constructor
  · intro good
    obtain ⟨es,h,end_⟩ := traversal ok good
    exact ⟨es,h,Nat.le_antisymm (h.within within) end_⟩
  · rintro ⟨es,h,end_⟩
    rw [h.resume ok,run,if_neg (by omega)]
    rfl

end Pass

end ViveProofs.Parser.Family
