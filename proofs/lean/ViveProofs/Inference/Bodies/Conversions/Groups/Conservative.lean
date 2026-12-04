-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Groups.Table

/-! Two initial contexts with the same raw source
    worlds admit the same conversion operands and
    the same selected typings and required positions. -/
namespace ViveProofs.Inference.Bodies.Conversions.Groups
open Vive.Surface Vive.Surface.Elaboration Unification

variable {p q : World → Prop} {law : Policy World Unit}

theorem retain_input (eq : Raw p law = Raw q law) (ok : p w) (k : law w ((),hs) ds) : q w :=
  (eq ▸ (show Raw p law w from ⟨ok,hs,ds,k⟩)).1

theorem possible_eq (eq : Raw p law = Raw q law) : possible p law = possible q law := by
  funext hs; apply propext
  constructor
  · rintro ⟨w,⟨⟩,ds,h,s⟩; exact ⟨w,(),ds,retain_input eq h s,s⟩
  · rintro ⟨w,⟨⟩,ds,h,s⟩; exact ⟨w,(),ds,retain_input eq.symm h s,s⟩

theorem resolved_eq (eq : Raw p law = Raw q law) : resolved p law = resolved q law := by
  unfold resolved
  rw [possible_eq eq]

theorem candidate (eq : Raw p law = Raw q law) (t : p w) (s : resolved p law w () ds) :
    q w ∧ resolved q law w () ds := by
  obtain ⟨hs,h,sel⟩ := s
  exact ⟨retain_input eq t h,hs,h,(possible_eq eq) ▸ sel⟩

theorem typed_eq (eq : Raw p law = Raw q law) : Typed p law = Typed q law := by
  funext w; apply propext
  constructor
  · rintro ⟨h,ds,x⟩; obtain ⟨k,y⟩ := candidate eq h x; exact ⟨k,ds,y⟩
  · rintro ⟨h,ds,x⟩; obtain ⟨k,y⟩ := candidate eq.symm h x; exact ⟨k,ds,y⟩

theorem allow (eq : Raw p law = Raw q law) (ok : Admissible p law env) : Admissible q law env := by
  obtain ⟨ds,⟨⟨w,h,s⟩,other⟩,legal⟩ := ok
  refine ⟨ds,⟨⟨w,candidate eq h s⟩,?_⟩,legal⟩
  rintro v ⟨⟩ uses g h
  obtain ⟨incoming,typed_⟩ := candidate eq.symm g h
  exact other _ _ _ incoming typed_

def Conservative (s : Headers.Schema) (ws : Array Work) (left right : Setup.Answer) :=
  Raw (Setup.Environments s left) (script s ws) = Raw (Setup.Environments s right) (script s ws)

theorem Conservative.valid (h : Conservative s ws a b) : Groups.valid s ws a = Groups.valid s ws b :=
  propext ⟨allow h,allow h.symm⟩

theorem Conservative.before (h : Conservative s ws a b) : Groups.before s ws a = Groups.before s ws b := congrArg Required h

theorem Conservative.after (h : Conservative s ws a b) : Groups.after s ws a = Groups.after s ws b := congrArg Required (typed_eq h)

theorem Conservative.report (h : Conservative s ws a b) (r : Report s ws a out) : Report s ws b out :=
  ⟨h.valid ▸ r.admissible,h.before ▸ r.policy,r.positions.trans h.after,r.names,r.empty⟩

end ViveProofs.Inference.Bodies.Conversions.Groups
