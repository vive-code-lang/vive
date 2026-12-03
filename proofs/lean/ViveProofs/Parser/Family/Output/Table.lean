-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Output.Row

/-! Each value tuple contributes one complete copy of the template.
    The buffer receives these copies in selection-table order. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow StaticBlock)
open Vive.Surface.Frame.FamilyOutput (Buffer copy selected)
open Vive.Surface.Frame.Substitution (environment)

namespace Output

inductive Copies (file : String) (b : StaticBlock) : List (Array String) → List ExpandedRow → Prop
  | empty : Copies file b [] []
  | next (first : Item file b v xs) (rest : Copies file b vs ys) : Copies file b (v::vs) (xs++ys)

def Selection (file : String) (b : StaticBlock) := Copies file b b.family.rows.toList

def emitOne (file : String) (b : StaticBlock) (s : Buffer) (v : Array String) :=
  copy (fun j => b.body.expandRow file j (environment b.family.names v)) 0 b.body.rows.size s

private theorem one_iff : emitOne file b s vs = .ok t ↔ ∃ rows, Item file b vs rows ∧ Flow s rows t := copy_iff selected_row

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

theorem Copies.size (h : Copies file b vs rows) : rows.length = vs.length * b.body.rows.size := by
  induction h with
  | empty => simp
  | next first _ ih =>
    rw [List.length_append,Each.length first,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

end Output

end ViveProofs.Parser.Family
