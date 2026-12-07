-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Named.Arguments
import ViveProofs.Parser.Family.Whole
import ViveProofs.Parser.Family.Block.Capture

/-! Character-level syntax for a definition header or a use. The
    closing parenthesis or brace consumes the last ordinary token of the
    complete mixed scan of the physical line. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
open Frame.DeclarationFamily (readLine header application)

namespace Declared

def Document (syntax_ : Reading α) (path row : String) (lineNum : Nat) (x : α) :=
  ∃ ts, Scanned path row lineNum ts ∧ Whole syntax_ path ts x

theorem readLine_iff {p : Parse α} {spec : Reading α}
    (read : ∀ {s x t}, Reads p s x t ↔ spec s x t) :
    readLine p path row lineNum = .ok v ↔ Document spec path row lineNum v := by
  unfold readLine
  constructor
  · intro valid
    cases got : lexFrame path row lineNum with
    | error => simp [got,bind,Except.bind] at valid
    | ok ts =>
      cases call : Pass.finish p {path,tokens:=ts} with
      | error => simp [got,call,bind,Except.bind] at valid
      | ok pair =>
        obtain ⟨x,t⟩ := pair
        by_cases pos : t.pos+1 = ts.size <;> simp [got,call,pos,bind,Except.bind,pure,Except.pure,failAt] at valid
        subst v
        exact ⟨ts,scanned_iff.mp got,t,read.mp (Parser.finish_iff.mp call),pos⟩
  · rintro ⟨ts,scan,t,parsed,last⟩
    have call := Parser.finish_iff.mpr (read.mpr parsed)
    simp [scanned_iff.mpr scan,call,last,bind,Except.bind,pure,Except.pure]

end Declared

end ViveProofs.Parser.Family
