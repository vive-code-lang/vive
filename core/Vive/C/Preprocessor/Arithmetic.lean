-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Preprocessor.Projection

/-!
Select the arithmetic-region prologue using the compiler and endian-conversion macros from the emitted condition.
-/

namespace Vive.C.Preprocessor.Arithmetic

open Scalar (Tokens)

abbrev condition := "(defined(__clang__) || defined(__GNUC__)) && defined(VV_BIG_WORD) && defined(VV_LITTLE_WORD)"

def enabled (defs : Defines) :=
  ((defs.lookup "__clang__").isSome || (defs.lookup "__GNUC__").isSome) &&
    (defs.lookup "VV_BIG_WORD").isSome && (defs.lookup "VV_LITTLE_WORD").isSome

private def tokens : Tokens :=
  [.symbol "(",.name "defined",.symbol "(",.name "__clang__",.symbol ")",.symbol "||",
   .name "defined",.symbol "(",.name "__GNUC__",.symbol ")",.symbol ")",.symbol "&&",
   .name "defined",.symbol "(",.name "VV_BIG_WORD",.symbol ")",.symbol "&&",
   .name "defined",.symbol "(",.name "VV_LITTLE_WORD",.symbol ")"]

private theorem lex : Preprocessor.tokenize condition = some tokens := by decide

theorem evaluated (cfg : Settings) (defs : Defines) : test cfg defs condition = some (enabled defs) := by
  simp only [test,lex,tokens,conditions,Option.bind_eq_bind,Option.some_bind,enabled]
  cases (defs.lookup "__clang__").isSome <;> cases (defs.lookup "__GNUC__").isSome <;>
    cases (defs.lookup "VV_BIG_WORD").isSome <;> cases (defs.lookup "VV_LITTLE_WORD").isSome <;> decide

open Projection (Control Tree)

def pick (use_ : Bool) : Control → Option Bool
  | .expression expr => if expr = condition then some use_ else none
  | .defined .. => none

theorem valid (cfg : Settings) (hit : pick (enabled defs) test_ = some take) :
    test_.evaluate cfg defs = some take := by
  cases test_ with
  | defined => contradiction
  | expression name =>
    change (if name = condition then some (enabled defs) else none) = some take at hit
    split at hit <;> try contradiction
    rename_i same
    subst name
    exact (evaluated cfg defs).trans hit

def relevant := Projection.relevantWith (pick false)

def select (use_ : Bool) := Projection.applyIf relevant (pick use_)

theorem body (hit : select use_ text = some output) : output = text ∨
    ∃ t : Tree, t.lines = text.splitOn "\n" ∧
      String.intercalate "\n" (Projection.reduce (pick use_) t).lines = output ∧
      ∀ cfg defs, enabled defs = use_ → Projection.active cfg defs (Projection.reduce (pick use_) t) = Projection.active cfg defs t := by
  rcases Projection.parsed hit with same | ⟨tree,source_,out⟩
  · exact .inl same
  refine .inr ⟨tree,source_,out,?_⟩
  rintro cfg defs rfl
  exact Projection.preserved tree _ (fun _ _ h => valid cfg h)

def probe (cfg : Settings) (defs : Defines) (k : Control) := if (pick false k).isSome then k.evaluate cfg defs else none

theorem probe_eq (cfg : Settings) (defs : Defines) : probe cfg defs = pick (enabled defs) := by
  funext k
  cases k with
  | defined => rfl
  | expression name =>
    by_cases test : name = condition
    · subst name
      simp [probe,pick,Control.evaluate,evaluated]
    · simp [probe,pick,test]

def specialize (use_ : Bool) := Scalar.Preprocessor.compile (select use_)
def actual (cfg : Settings) (defs : Defines) := Scalar.Preprocessor.compile (Projection.applyIf relevant (probe cfg defs))

theorem selected (cfg : Settings) (defs : Defines) : actual cfg defs = specialize (enabled defs) := by
  rw [actual,probe_eq]
  rfl

end Vive.C.Preprocessor.Arithmetic
