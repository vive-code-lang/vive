-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Transform

/-! In a successful expansion, pending block headers coincide
    precisely with strict increases of the next row's column.
    At the next row, the braced and EBNF passes agree on the live
    column stack. The automatic outer braces enclose the entire body. -/
namespace ViveProofs.Parser.Layout
open Vive.Surface
open Grammar.Layout (Dedents Shift indent dedent)

theorem aligned.bound (h : aligned first level parents k stack) : first.column ≤ level := by
  cases h with
  | here => exact Nat.le_refl _
  | pop above _ => exact Nat.le_of_lt above

theorem Rows.bound (h : Rows path ts codes flag i level parents output) (live : i+1 < ts.size) :
    col ts i ≤ level := by
  cases h with
  | done => omega
  | delimiter _ align | line _ align => exact align.bound

theorem Printed.opens_iff (h : Printed path ts codes flag i j e)
    (next : Rows path ts codes flag j (levelAt ts i j e) (parentsAt ts i e parents) output) :
    e.ending.opens = true ↔ Deeper ts i j := by
  refine ⟨h.child,?_⟩
  rintro ⟨live,deeper⟩
  have bound := next.bound live
  by_cases no : e.ending.opens
  · exact no
  simp only [levelAt,if_neg no,col] at bound
  omega

/-- Applying a pending open and the subsequent alignment gives exactly
    an EBNF shift from the just-finished line's column stack. -/
theorem Printed.shift (h : Printed path ts codes flag i j e)
    (pops : aligned ts[j]! (levelAt ts i j e) (parentsAt ts i e parents) k stack) :
    Shift ts[j]! (col ts i :: parents)
      (if e.ending.opens then [indent ts[j]!] else List.replicate k (dedent ts[j]!))
      (col ts j :: stack) := by
  by_cases yes : e.ending.opens
  · have deeper := (h.child yes).2
    simp only [yes,↓reduceIte,aligned,levelAt,parentsAt,col] at pops ⊢
    cases pops with
    | here => exact .deeper deeper
    | pop lt _ => omega
  · simp only [if_neg yes,levelAt,parentsAt] at pops ⊢
    exact .align pops

theorem Rows.final (h : Rows path ts codes flag i level parents output) :
    ∃ xs, output = xs ++ [brace ts.back!,ts.back!] := by
  induction h with
  | done => exact ⟨_,rfl⟩
  | delimiter _ _ _ _ ih =>
    obtain ⟨xs,rfl⟩ := ih
    exact ⟨_ ++ _ :: xs,by rw [List.append_assoc]; rfl⟩
  | line _ _ _ _ _ ih =>
    obtain ⟨xs,rfl⟩ := ih
    exact ⟨_ ++ xs,(List.append_assoc _ _ _).symm⟩

theorem Braced.enclosed (h : Braced path ts codes result) :
    ∃ inner, result.toList = opened ts[0]! :: inner ++ [brace ts.back!,ts.back!] := by
  obtain ⟨xs,rows,seq⟩ := h
  obtain ⟨ys,rfl⟩ := rows.final
  exact ⟨ys,seq⟩

end ViveProofs.Parser.Layout
