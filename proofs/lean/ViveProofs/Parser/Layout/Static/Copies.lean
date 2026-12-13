-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Rules

/-! The array fold for a family contributes one block per row in
    order. Each recursive expansion runs on a smaller input than
    its enclosing directive. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Vive.Surface.Frame (rowTemplate bindRow)
open Vive.Surface.Frame.Logical.Static (expand enclose)

def Earlier (path : String) (n : Nat) :=
  ∀ {codes} {ts out : Array Token}, ts.size < n → (expand codes path ts = .ok out ↔ Expansion codes path ts out)

def Pattern.Ready (p : Pattern) (codes : Frame.Family.Scope) (path : String) :=
  ∀ {row bound out}, p.Binds row bound →
    (expand codes path (bound.push p.marker) = .ok out ↔
      Expansion codes path (bound.push p.marker) out)

theorem Selected.ready (h : Selected codes path ts i (.family f) first body) (prior : Earlier path ts.size) :
    (pattern ts i levels f first body codes.sites).Ready codes path := fun bound => prior (h.smaller bound)

def copy (codes : Frame.Family.Scope) (path : String) (p : Pattern) (out : Array Token) (row : Array String × Nat) := do
  let bound := bindRow p.selection.names row.1 (Vive.Surface.Frame.RowBinding.dedent (rowTemplate p.source) p.shift) (p.selection.origins row.2) p.sources
  let nested ← expand codes path (bound.push p.marker)
  return enclose out p.anchor p.splice nested (p.outer codes) row.2

private theorem enclosed (codes : Frame.Family.Scope) (p : Pattern) (acc body : Array Token) :
    (enclose acc p.anchor p.splice body (p.outer codes) n).toList = acc.toList ++ p.block codes n body := by
  cases h : p.splice <;> simp [enclose,Pattern.block,h]

private theorem copy_iff (ready : Pattern.Ready p codes path) :
    copy codes path p acc row = .ok result ↔ ∃ bound body,
      p.Binds row bound ∧ Expansion codes path (bound.push p.marker) body ∧ enclose acc p.anchor p.splice body (p.outer codes) row.2 = result := by
  unfold copy
  rw [bind_result]
  constructor
  · rintro ⟨body,exec,eq⟩
    refine ⟨_,body,Template.row_iff.mp rfl,(ready (Template.row_iff.mp rfl)).mp exec,Except.ok.inj eq⟩
  · rintro ⟨bound,body,bind,exec,rfl⟩
    refine ⟨body,?_,rfl⟩
    rw [Template.row_iff.mpr bind]
    exact (ready bind).mpr exec

private theorem folded (ready : Pattern.Ready p codes path) (rows : List (Array String × Nat)) :
    rows.foldlM (copy codes path p) acc = .ok result ↔
      ∃ xs, Copies codes path p rows xs ∧ result.toList = acc.toList ++ xs := by
  induction rows generalizing acc with
  | nil =>
    constructor
    · intro h; cases Except.ok.inj h; exact ⟨[],.nil,by simp⟩
    · rintro ⟨xs,items,eq⟩
      cases items
      rw [List.append_nil] at eq
      cases Array.toList_inj.mp eq
      rfl
  | cons row rows ih =>
    rw [List.foldlM_cons,bind_result]
    constructor
    · rintro ⟨mid,one,tail⟩
      obtain ⟨_,body,bound,nested,rfl⟩ := (copy_iff ready).mp one
      obtain ⟨ys,more,eq⟩ := ih.mp tail
      exact ⟨_,.cons bound nested more,by simpa [enclosed] using eq⟩
    · rintro ⟨xs,items,eq⟩
      cases items with
      | cons bound nested more =>
        refine ⟨_,(copy_iff ready).mpr ⟨_,_,bound,nested,rfl⟩,ih.mpr ⟨_,more,?_⟩⟩
        simpa [enclosed] using eq

theorem copies_iff (ready : Pattern.Ready p codes path) (rows : Array (Array String × Nat)) :
    rows.foldlM (copy codes path p) acc = .ok result ↔
      ∃ xs, Copies codes path p rows.toList xs ∧ result.toList = acc.toList ++ xs := by
  rw [←Array.foldlM_toList]
  exact folded ready rows.toList

end ViveProofs.Parser.Layout.Static
