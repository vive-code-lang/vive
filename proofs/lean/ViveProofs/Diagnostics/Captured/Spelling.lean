-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Captured.Identity
import ViveProofs.CoreSyntax.Types.Spelling

/-! The original identifier or the head of its typed declaration is the exact printed name. -/
namespace ViveProofs.Diagnostics.Captured
open Vive.Core

open Vive.Source.Targets (name)
open CoreSyntax.Types (Application applied)
open Grammar.Lexical (Initial Subsequent)

private theorem noAngle (ok : CoreSyntax.Header.Name n) : '<' ∉ n.toList :=
  ok.excludes (by unfold Subsequent Initial; decide)

theorem bare {s : String} (plain : '<' ∉ s.toList) : name s = s :=
  CoreSyntax.Types.takeAtom plain

private theorem angle (s tail : String) (plain : '<' ∉ s.toList) : name (s ++ "<" ++ tail) = s := by
  have lead : (s ++ "<" ++ tail).toList = s.toList ++ '<' :: tail.toList := by
    change (s.toList ++ ['<']) ++ _ = _
    simp
  exact CoreSyntax.Types.takeHead lead plain

private theorem target (clean : '<' ∉ n.toList) : name (applied n args) = n := by
  unfold applied
  split
  · exact bare clean
  · rw [String.append_assoc (n ++ "<")]
    exact angle _ _ clean

private theorem simple (app : Application src n args) : '<' ∉ n.toList := by
  unfold Application at app
  generalize Text.strip src.toList = chars at app
  cases app with
  | slice => decide
  | atom _ ctor | app _ ctor _ => exact noAngle ctor.2.2

/-- On a packed physical procedure name with ordinary angle-bracket
    parameters, both declaration parsing and lexical renaming choose
    the part before the type parameter list. -/
theorem Spelling.packed (h : Spelling token printed) (compact : Text.compact token = token)
    (ordinary : '.' ∉ token.toList) : printed = name token := by
  cases h with
  | renamed => rfl
  | typed sig spec =>
    obtain ⟨args,_,app,_⟩ := spec.2.2
    rw [←compact,app.spell ordinary]
    exact (target (simple app)).symm

/-- A physical identifier prints verbatim, including a hyphen or
    underscore in its original spelling. -/
theorem Spelling.identifier (h : Spelling token printed) (ok : CoreSyntax.Header.Name token) : printed = token := by
  have plain := ok.excludes (c := '.') (by unfold Subsequent Initial; decide)
  exact (h.packed (CoreSyntax.Types.packed_name ok) plain).trans (bare (noAngle ok))

end ViveProofs.Diagnostics.Captured
