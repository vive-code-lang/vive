-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.IntegerSource.Steps
import ViveProofs.Renderer.Statement

/-! The text of each part of the checked integer plan reparses
    to the prescribed action sequence in order. -/
namespace ViveProofs.Renderer.IntegerSource
open Vive.Core

open Operands (Simple Phrase)
open Native
open Vive.C (label go)
open Vive.C.Statement (Targets)
open Statement (plain)

@[simp] theorem reject_plain (uses : Targets) (no : Nat) (test : String) :
    plain uses (Integer.reject (go no) test) = reject test no := by
  simp [Integer.reject,reject,go,jump]

theorem stage (ok : ValidCompute r s) (a : Simple sa x scope) (b : Simple sb y scope) (uses : Targets) (no : Nat) :
    Code scope (plain uses (s.render sa sb (go no))) [ScalarC.compute s x y (label no)] := by
  cases s with
  | convert =>
    rw [Integer.Stage.render,reject_plain]
    simpa only [ScalarC.compute,ScalarC.builtin,String.append_assoc] using Code.overflow .add a .zero no
  | overflow fn l h =>
    rw [Integer.Stage.render,reject_plain]
    exact Code.overflow fn (operand a b ok.1) (operand a b ok.2) no
  | shiftRight m =>
    change m < 64 at ok
    rw [Integer.Stage.render,Statement.text]
    exact Code.assign temp ((right a b m (by omega)).power 1) (by decide)
  | quotient =>
    rw [Integer.Stage.render,Statement.text]
    exact Code.assign temp ((divide a b).power 1) (by decide)
  | remainder signed =>
    rw [Integer.Stage.render,Statement.text]
    cases signed
    · exact Code.assign temp ((modulo a b).power 1) (by decide)
    · exact Code.assign temp ((signed_modulo a b).power 1) (by decide)

private theorem special (a : Simple sa x scope) (b : Simple sb y scope) (n : Int) :
    Phrase 3 (sa ++ " == " ++ Integer.constant n ++ " && " ++ sb ++ " == -1")
      (.andAlso (.binary .eq x (ScalarC.constant n)) (.binary .eq y ScalarC.minusOne)) scope := by
  have first := a.binary (literal n) "==" 7 (.binary .eq)
  have second := b.binary .negOne "==" 7 (.binary .eq)
  simpa only [ScalarC.minusOne,String.append_assoc] using first.composed second "&&" 3 .andAlso

private theorem text_string (s : String) : toString s = s := rfl

theorem guarded (ok : ValidCheck r g) (a : Simple sa x scope) (b : Simple sb y scope) (no : Nat)
    (later : Code scope (plain uses cont) more) :
    Code scope (plain uses (g.render sa sb (go no) cont)) (ScalarC.checks g x y (label no) ++ more) := by
  cases g with
  | none => exact later
  | count m =>
    change m ≤ 64 at ok
    have test := (promoted b).binary (.number (n := m) (by omega)) ">=" 8 (.binary .ge)
    rw [Integer.Precheck.render,Statement.append,reject_plain]
    simpa only [text_string,String.append_empty,ScalarC.checks] using (Code.test test (by decide) no).concat later
  | divisor min =>
    have zero_ : Phrase 7 (sb ++ " == 0") (.binary .eq y (.literal .int 0)) scope := by
      simpa only [String.append_assoc] using b.binary .zero "==" 7 (.binary .eq)
    have nonzero := Code.test zero_ (by decide) no
    cases min with
    | none =>
      rw [Integer.Precheck.render,Statement.append,reject_plain]
      exact nonzero.concat later
    | some n =>
      simp only [Integer.Precheck.render,Statement.append,reject_plain]
      exact nonzero.concat ((Code.test (special a b n) (by decide) no).concat later)

theorem refinements (a : Simple sa x scope) (d : IntDomain) (uses : Targets) (no : Nat) (beforeCast := false) :
    Code scope (plain uses (Integer.refinements d sa (go no) beforeCast))
      (ScalarC.refinements d (label no) x beforeCast) := by
  have lower (n : Int) := a.group.binary (casted d.rep (literal n)) "<" 8 (.binary .lt)
  have upper (n : Int) := a.group.binary (casted d.rep (literal n)) ">" 8 (.binary .gt)
  have both (l h : Int) := (lower l).composed (upper h) "||" 2 .orElse
  unfold Integer.refinements Integer.invalid ScalarC.refinements ScalarC.boundTests
  by_cases empty : d.hi < d.lo
  · cases beforeCast <;> simp [empty, Integer.boundChecks, Vive.C.Statement.join] <;>
      exact Code.test (Simple.one.power 1) (by decide) no
  simp only [if_neg empty]
  simp only [String.append_assoc] at lower upper both
  cases Integer.lowerTest? d <;> cases Integer.upperTest? d <;>
    simp [Integer.boundChecks, Vive.C.Statement.join, text_string, String.append_assoc]
  · exact Code.empty
  · exact Code.test (upper _) (by decide) no
  · exact Code.test (lower _) (by decide) no
  · rename_i l h
    cases beforeCast <;> simp [Vive.C.Statement.join, String.append_assoc]
    · exact (Code.test (lower l) (by decide) no).concat (Code.test (upper h) (by decide) no)
    · exact Code.test (both l h) (by decide) no

end ViveProofs.Renderer.IntegerSource
