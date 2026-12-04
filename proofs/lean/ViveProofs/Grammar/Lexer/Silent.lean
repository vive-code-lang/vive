-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Locations

/-! A complete source interval containing only whitespace and
    comments. Its successful token stream consists solely of
    the end marker at the original closing position. -/
namespace ViveProofs.Grammar.Lexer
open Vive.Surface (Token lexMixed)

inductive Silent (mode : Bool) : List Char → Prop
  | eof : Silent mode []
  | skip (quiet : (select mode c cs).visible = false)
      (best : Longest ((select mode c cs).form mode c) (c::cs) piece rest)
      (moves : piece ≠ []) (more : Silent mode rest) : Silent mode (c::cs)

theorem Silent.scan (h : Silent mode xs) :
    Scan mode path site xs (.ok [(advance site xs).token "<eof>"]) := by
  induction h generalizing site with
  | eof => exact .eof
  | @skip c cs piece rest quiet best live _ ih =>
    have read := Scan.consume best live (ih (site:=advance site piece))
    have eq : advance (advance site piece) rest = advance site (c::cs) := by rw [best.split,advance_append]
    simpa [Category.keep,quiet,eq,Except.map] using read

theorem Scan.silent (h : Scan mode path site xs result) (ok : result = .ok ts) (few : ts.length ≤ 1) :
    Silent mode xs := by
  induction h generalizing ts with
  | eof => exact .eof
  | reject => cases ok
  | @consume c cs piece rest site result best live tail ih =>
    cases result with
    | error => cases ok
    | ok rows =>
      obtain ⟨_,split,_⟩ := tail.locations
      have nonempty : 0 < rows.length := by simp [split]
      cases ok
      cases quiet : (select mode c cs).visible
      · simp [Category.keep,quiet] at few
        exact .skip quiet best live (ih rfl few)
      · simp [Category.keep,quiet] at few
        simp [few] at nonempty

theorem silent_iff :
    (∃ ts, lexMixed path src line = .ok ts ∧ ts.size ≤ 1) ↔ Silent true src.toList := by
  constructor
  · rintro ⟨_,ok,few⟩; exact (lexMixed_ok_iff.mp ok).silent rfl few
  · intro h; exact ⟨#[_],lexMixed_ok_iff.mpr h.scan,Nat.le_refl _⟩

end ViveProofs.Grammar.Lexer
