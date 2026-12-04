-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lexer

/-! Ignoring the last span recovers the original production token
    stream. The scanner's terminal callback is used by body edits. -/
namespace ViveProofs.Grammar.Lexer
open Vive.Surface Vive.Surface.Lexer

theorem scan_tokens (src path mode pos l c out) :
    scanTokens src path mode pos l c out =
      if h : pos < src.utf8ByteSize then
        scanStep src path mode pos l c h fun i line col word =>
          scanTokens src path mode i.val line col
            (match word with | some s => out.push ((Site.atPosition l c).token s) | none => out)
      else .ok (out.push ((Site.atPosition l c).token "<eof>")) := by
  conv => lhs; unfold scanTokens scanWith
  split
  · rw [scanMore]
    rfl
  · rfl

private theorem map_step (f : α → β) (k : Offset pos → Nat → Nat → Option String → Except String α) :
    (scanStep src path mode pos line col live k).map f =
      scanStep src path mode pos line col live (fun i l c w => (k i l c w).map f) := by
  unfold scanStep
  dsimp only
  repeat' first | rfl | split

theorem map_more (f : α → β) (finish : Nat → Array Token → α) (src path mode pos l c live out) :
    (scanMore src path mode finish pos l c live out).map f =
      scanMore src path mode (fun p ts => f (finish p ts)) pos l c live out := by
  conv => lhs; arg 2; rw [scanMore]
  conv => rhs; rw [scanMore]
  rw [map_step]
  congr 1
  funext i line col word
  dsimp only
  split
  · apply map_more
  · rfl
termination_by src.utf8ByteSize - pos
decreasing_by have := i.property; omega

theorem map_scan (f : α → β) (finish : Nat → Array Token → α) (src path mode pos l c out) :
    (scanWith src path mode finish pos l c out).map f =
      scanWith src path mode (fun p ts => f (finish p ts)) pos l c out := by
  unfold scanWith
  split
  · apply map_more
  · rfl

end ViveProofs.Grammar.Lexer
