-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Pass.Walk

/-! Each source row before the final cursor belongs to exactly
    one consumed interval, including skipped definition bodies
    and table headers spanning several rows. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamilies StaticBlock)
open Vive.Surface.Frame.FamilyPass
open Vive.Surface.Frame.DeclarationFamily (Use)
open Vive.Core.Result (bind_ok)

namespace Pass

def Covers (e : Event) (i : Nat) := e.first ≤ i ∧ i < e.stop

def Ordered (events : List Event) := events.Pairwise (fun x y => x.stop ≤ y.first)

theorem Walk.range (h : Walk path lines mask fs s es t) (mem : e ∈ es) :
    s.pos ≤ e.first ∧ e.first < e.stop ∧ e.stop ≤ t.pos := by
  induction h with
  | here => contradiction
  | next live step rest ih =>
    have := step.forward live
    have := step.span
    have := rest.forward
    rcases List.mem_cons.mp mem with rfl|more
    · omega
    · have := ih more; omega

theorem Walk.ordered (h : Walk path lines mask fs s es t) : Ordered es := by
  induction h with
  | here => exact .nil
  | next _ step rest ih =>
    refine .cons ?_ ih
    intro e mem
    have := step.span
    have := rest.range mem
    omega

theorem Walk.covers_iff (h : Walk path lines mask fs s es t) :
    (∃ e ∈ es, Covers e i) ↔ s.pos ≤ i ∧ i < t.pos := by
  constructor
  · rintro ⟨_,mem,lo,hi⟩
    have := h.range mem
    omega
  · intro bounds
    induction h with
    | here => omega
    | @next s e u es t live step rest ih =>
      have span := step.span
      by_cases before : i < e.stop
      · exact ⟨e,.head _,by unfold Covers; omega⟩
      · obtain ⟨x,mem,cover⟩ := ih (by omega)
        exact ⟨x,.tail e mem,cover⟩

theorem Ordered.unique (h : Ordered es) (xmem : x ∈ es) (ymem : y ∈ es)
    (left : Covers x i) (right : Covers y i) : x = y := by
  unfold Covers at left right
  induction h with
  | nil => contradiction
  | cons first _ ih =>
    rcases List.mem_cons.mp xmem with rfl|l <;> rcases List.mem_cons.mp ymem with rfl|r
    · rfl
    · have := first y r; omega
    · have := first x l; omega
    · exact ih l r

end Pass

end ViveProofs.Parser.Family
