-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Output.Row

/-! Each value tuple contributes one complete copy of the template.
    The buffer receives these copies in selection-table order. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow StaticBlock)
open Vive.Surface.Frame.FamilyOutput (Buffer copy selected enter dedent)
open Vive.Surface.Frame.Substitution (environment)

namespace Output

def width (b : StaticBlock) := b.body.rows.size+2

def scopedRows (b : StaticBlock) (body : List ExpandedRow) :=
  ([enter (b.body.first+1)] ++ body) ++ [dedent (b.body.first+1)]

def ScopedItem (file : String) (b : StaticBlock) (v : Array String) (xs : List ExpandedRow) :=
  ∃ body, Item file b v body ∧ xs = scopedRows b body

theorem ScopedItem.length (h : ScopedItem file b v xs) : xs.length = width b := by
  obtain ⟨body,item,rfl⟩ := h
  simp [scopedRows,width,Each.length item]

inductive Copies (file : String) (b : StaticBlock) : List (Array String) → List ExpandedRow → Prop
  | empty : Copies file b [] []
  | next (first : ScopedItem file b v xs) (rest : Copies file b vs ys) : Copies file b (v::vs) (xs++ys)

def Selection (file : String) (b : StaticBlock) := Copies file b b.family.rows.toList

def render (file : String) (b : StaticBlock) (s : Buffer) (v : Array String) :=
  copy (fun j => b.body.expandRow file j (environment b.family.names v)) 0 b.body.rows.size
    (s.push (enter (b.body.first+1)))

def emitOne (file : String) (b : StaticBlock) (s : Buffer) (v : Array String) : Except String Buffer := do
  let rows ← render file b s v
  return rows.push (dedent (b.body.first+1))

theorem one_iff : emitOne file b s vs = .ok t ↔
    ∃ rows, ScopedItem file b vs rows ∧ Flow s rows t :=
  enclosed_iff (copy_iff selected_row)

theorem copies_iff : List.foldlM (emitOne file b) s vs = .ok t ↔ ∃ rows, Copies file b vs rows ∧ Flow s rows t := by
  induction vs generalizing s with
  | nil =>
    constructor
    · rintro ⟨⟩; exact ⟨[],.empty,flow_iff.mp rfl⟩
    · rintro ⟨_,rows,effect⟩; cases rows; exact congrArg Except.ok (flow_iff.mpr effect)
  | cons v vs ih =>
    rw [List.foldlM_cons]
    constructor
    · intro ok
      obtain ⟨mid,read,done⟩ := Vive.Core.Result.bind_ok ok
      obtain ⟨a,first,pre⟩ := one_iff.mp read
      obtain ⟨b,rest,post⟩ := ih.mp done
      exact ⟨a++b,.next first rest,pre.append post⟩
    · rintro ⟨_,h,flow⟩
      cases h with
      | next head tail =>
        obtain ⟨mid,pre,post⟩ := flow.cut
        rw [one_iff.mpr ⟨_,head,pre⟩]
        exact ih.mpr ⟨_,tail,post⟩

theorem selected_iff : selected file b s = .ok t ↔ ∃ rows, Selection file b rows ∧ Flow s rows t := by
  unfold selected
  rw [←Array.foldlM_toList]
  exact copies_iff

theorem Copies.size (h : Copies file b vs rows) : rows.length = vs.length * width b := by
  induction h with
  | empty => simp
  | next first _ ih =>
    rw [List.length_append,first.length,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

end Output

end ViveProofs.Parser.Family
