-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Output
import ViveProofs.Parser.Family.Scope.Position
import ViveProofs.Parser.Family.Mode.Change

/-! The emitted rows append to the existing buffer. The arithmetic
    state is determined by the last arithmetic mode directive among
    these rows, or by the incoming state if they contain none. -/
namespace ViveProofs.Parser.Family
open Vive.Source (ArithmeticMode)
open Vive.Surface.Frame (ExpandedRow)
open Vive.Surface.Frame.FamilyOutput (Buffer)

namespace Output

def current (prior : ArithmeticMode) (rows : List ExpandedRow) (following : ArithmeticMode) :=
  Scope.Search (fun row => Mode.Selects row.text) rows (prior = ·) following

def Flow (input : Buffer) (rows : List ExpandedRow) (out : Buffer) :=
  out.rows.toList = input.rows.toList ++ rows ∧ current input.arithmetic rows out.arithmetic

private theorem written (s : Buffer) (rows : List ExpandedRow) :
    (rows.foldl Buffer.add s).rows.toList = s.rows.toList ++ rows := by
  induction rows generalizing s with
  | nil => simp
  | cons r rs ih => rw [List.foldl_cons,ih]; simp [Buffer.add]

private theorem following (s : Buffer) (rows : List ExpandedRow) :
    (rows.foldl Buffer.add s).arithmetic = m ↔ current s.arithmetic rows m :=
  Scope.fold (f:=Buffer.add) (lookup:=fun s m => s.arithmetic = m) (fun _ _ _ => Mode.change_row)

theorem current_unique (h : current prev rows a) (k : current prev rows b) : a = b := by
  let base : Buffer := {arithmetic:=prev}
  exact ((following base rows).mpr h).symm.trans ((following base rows).mpr k)

theorem flow_iff : rows.foldl Buffer.add s = out ↔ Flow s rows out := by
  constructor
  · rintro rfl; exact ⟨written s rows,(following s rows).mp rfl⟩
  · rintro ⟨copy,effect⟩
    have head := Array.toList_inj.mp ((written s rows).trans copy.symm)
    have mode := (following s rows).mpr effect
    generalize rows.foldl Buffer.add s = t at *
    cases out; cases t
    cases head; cases mode; rfl

theorem Flow.append (h : Flow s left t) (k : Flow t right u) : Flow s (left++right) u := by
  rw [←flow_iff,List.foldl_append,flow_iff.mpr h,flow_iff.mpr k]

theorem Flow.cut (h : Flow s (xs++ys) t) : ∃ u, Flow s xs u ∧ Flow u ys t := by
  rw [←flow_iff,List.foldl_append] at h
  exact ⟨_,flow_iff.mp rfl,flow_iff.mp h⟩

theorem Flow.prefix (h : Flow s xs t) : s.rows.toList <+: t.rows.toList := ⟨xs,h.1.symm⟩

theorem Flow.unique (h : Flow s xs t) (k : Flow s xs u) : t = u := (flow_iff.mpr h).symm.trans (flow_iff.mpr k)

end Output

end ViveProofs.Parser.Family
