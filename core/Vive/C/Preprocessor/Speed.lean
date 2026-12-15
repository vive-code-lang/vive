-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Preprocessor

/-! A speed predicate is a C preprocessor expression that depends
    only on whether optimization is enabled for speed. The grammar
    includes Boolean combinations of the two optimization macros.
    A four-entry truth table checks that all three other settings
    agree, using the same evaluator as the physical runtime header. -/
namespace Vive.C.Preprocessor.Speed
open Scalar (Tokens)

abbrev optimized := "__OPTIMIZE__"
abbrev size := "__OPTIMIZE_SIZE__"
def enabled (d : Defines) := (d.lookup optimized).isSome && !(d.lookup size).isSome
def environment (opt compact : Bool) : Defines :=
  (if opt then [(optimized,"1")] else []) ++ (if compact then [(size,"1")] else [])

inductive Only : Tokens → Prop where
  | empty : Only []
  | symbol (rest : Only ts) : Only (.symbol s :: ts)
  | number (rest : Only ts) : Only (.number n :: ts)
  | defined (opt : k = optimized ∨ k = size) (rest : Only ts) :
      Only (.name "defined" :: .symbol "(" :: .name k :: .symbol ")" :: ts)

private def only : (ts : Tokens) → Option (PLift (Only ts))
  | [] => some ⟨.empty⟩
  | .symbol _ :: ts => do return ⟨.symbol (← only ts).down⟩
  | .number _ :: ts => do return ⟨.number (← only ts).down⟩
  | .name "defined" :: .symbol "(" :: .name k :: .symbol ")" :: ts =>
    if h : k = optimized ∨ k = size then do return ⟨.defined h (← only ts).down⟩ else none
  | _ => none

private def base : Settings := { builtin := fun _ => none }
def evaluate (opt compact : Bool) := test base (environment opt compact)

private theorem used (d : Defines) (k : String) (key : k = optimized ∨ k = size) :
    ((environment (d.lookup optimized).isSome (d.lookup size).isSome).lookup k).isSome = (d.lookup k).isSome := by
  rcases key with rfl | rfl <;> cases (d.lookup optimized).isSome <;> cases (d.lookup size).isSome <;> rfl

private theorem selected (h : Only ts) (settings : Settings) (d : Defines) :
    conditions base (environment (d.lookup optimized).isSome (d.lookup size).isSome) ts = conditions settings d ts := by
  induction h with
  | empty => rfl
  | symbol _ ih | number _ ih => simp only [conditions,ih]
  | defined key _ ih => simp only [conditions,used d _ key,ih]

private theorem relevant (lex : Preprocessor.tokenize expr = some ts) (h : Only ts) (settings : Settings) (d : Defines) :
    evaluate (d.lookup optimized).isSome (d.lookup size).isSome expr = test settings d expr := by
  simp only [evaluate,test,lex,Option.bind_eq_bind,Option.some_bind,selected h settings d]

structure Table (expr : String) where
  cold : Bool
  hot : Bool
  inputs : ∃ ts, Preprocessor.tokenize expr = some ts ∧ Only ts
  plain : evaluate false false expr = some cold
  compact : evaluate true true expr = some cold
  compactOnly : evaluate false true expr = some cold
  speed : evaluate true false expr = some hot

def Table.pick (t : Table expr) (fast : Bool) := if fast then t.hot else t.cold

private def parse (expr : String) : Option (Table expr) :=
  match lex : Preprocessor.tokenize expr with
  | none => none
  | some ts => do
    let h ← only ts
    match a : evaluate false false expr,b : evaluate true false expr with
    | some cold,some hot =>
      if ok : evaluate true true expr = some cold ∧ evaluate false true expr = some cold then
        return ⟨cold,hot,⟨ts,lex,h.down⟩,a,ok.1,ok.2,b⟩
      else none
    | _,_ => none

abbrev condition := "defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)"

private def ordinary := parse condition

/-- A leading query of a different target macro cannot satisfy `Only`. -/
private def foreignMacro (expr : String) :=
  let first := expr.toSubstring.dropWhile (fun c => c == '(' || c == '!' || c.isWhitespace)
  if (first.take 8).toString != "defined(" then false else
  let id := ((first.drop 8).trimLeft.takeWhile fun c => c.isAlphanum || c == '_').toString
  !id.isEmpty && id != optimized && id != size

/-- Reuse the validated table for the ordinary worker condition. -/
def inspect (expr : String) : Option (Table expr) :=
  if same : condition = expr then same ▸ ordinary else if foreignMacro expr then none else parse expr

theorem Table.valid (t : Table expr) (settings : Settings) (d : Defines) :
    test settings d expr = some (t.pick (enabled d)) := by
  obtain ⟨_,lex,h⟩ := t.inputs
  rw [←relevant lex h,enabled]
  cases (d.lookup optimized).isSome <;> cases (d.lookup size).isSome
  · exact t.plain
  · exact t.compactOnly
  · exact t.speed
  · exact t.compact

end Vive.C.Preprocessor.Speed
