-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Region.Ordered.Directives

/-!
Identify the vectorization requests activated by the compiler macros at the function and at both recurrence loops. The exact directive strings are fields of the ordered helper receipt.
-/

namespace ViveProofs.Renderer.Views.Region.Ordered

open Vive.C Preprocessor
open Vive.C.Views.Region.Ordered (oldGcc clang newGcc noVectorFn noVectorClang noVectorGcc functionDirective loopDirective Encoding older recent)
open Vive.C.Preprocessor.Projection (Tree Directive active)
open Scalar (Tokens)

private def cl : Tokens := [.name "defined",.symbol "(",.name "__clang__",.symbol ")"]
private theorem lexCl : Preprocessor.tokenize clang = some cl := by decide


def usesClang (defs : Defines) := (defs.lookup "__clang__").isSome
def version (defs : Defines) := defs.decimal "__GNUC__"
variable (cfg : Settings) (defs : Defines) (gcc : version defs = some major)

private theorem clang_test : test cfg defs clang = some (usesClang defs) := by
  simp only [test,lexCl,cl,conditions,Option.bind_eq_bind,Option.some_bind,usesClang]
  cases (defs.lookup "__clang__").isSome <;> decide

include gcc in
private theorem old_test (e : Encoding) : test cfg defs oldGcc = some (!usesClang defs && decide (major<14)) := by
  unfold version at gcc
  simp only [test,e.before14,older,conditions,Option.bind_eq_bind,Option.some_bind,usesClang,gcc]
  cases (defs.lookup "__clang__").isSome <;> cases decide (major < 14) <;> decide

include gcc in
private theorem recent_test (e : Encoding) : test cfg defs newGcc = some (decide (14 ≤ major)) := by
  unfold version at gcc
  simp only [test,e.since14,recent,conditions,Option.bind_eq_bind,Option.some_bind,gcc]
  cases decide (14 ≤ major) <;> decide

private def attr (e : Encoding) : Directive := ⟨"#if " ++ oldGcc,.expression oldGcc,e.startFn⟩
private def onClang (e : Encoding) : Directive := ⟨"#if " ++ clang,.expression clang,e.startLoop⟩
private def onModern (e : Encoding) : Directive := ⟨"#if " ++ newGcc,.expression newGcc,e.otherLoop⟩

def fnTree (e : Encoding) : Tree :=
  .when (attr e) (.plain [noVectorFn] (by simpa using e.functionText))

def loopTree (e : Encoding) : Tree :=
  .alternative (onClang e) (onModern e)
    (.plain [noVectorClang] (by simpa using e.clangText))
    (.plain [noVectorGcc] (by simpa using e.gccText))

theorem lines (e : Encoding) : String.intercalate "\n" (fnTree e).lines = functionDirective ∧
    String.intercalate "\n" (loopTree e).lines = loopDirective := by
  simp only [fnTree,loopTree,Projection.Tree.lines,attr,onClang,onModern,Projection.otherwise]
  decide

include gcc in
theorem directives (e : Encoding) :
    active cfg defs (fnTree e) = some (if !usesClang defs && major < 14 then [noVectorFn] else []) ∧
    active cfg defs (loopTree e) = some (if usesClang defs then [noVectorClang] else if 14 ≤ major then [noVectorGcc] else []) := by
  simp only [active,fnTree,loopTree,attr,onClang,onModern,Vive.C.Preprocessor.Projection.Control.evaluate,old_test cfg defs gcc e,clang_test cfg defs,
    recent_test cfg defs gcc e,Option.bind_eq_bind,Option.some_bind]
  cases h : usesClang defs <;> by_cases le : 14 ≤ major <;> simp [le,show (major < 14) = (¬ 14 ≤ major) from propext (by omega)]

end ViveProofs.Renderer.Views.Region.Ordered
