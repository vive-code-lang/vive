-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Template.Reader
import ViveProofs.Grammar.Layout
import Vive.Surface.Frame.Family.Header

/-! A syntax input can select a statement or introduce a function.
    Match all of its tokens at their original columns. -/
namespace ViveProofs.Grammar.Layout.Template
open Vive.Surface
open Vive.Surface.Frame.Template (entry progress)
open Parser.Layout.Template (Entry)

structure Loop where
  first : Nat
  stop : Nat
  names : Array String

private def close? (ts : Array Token) (first : Nat) := Id.run do
  let mut depth := 0
  for k in [first:ts.size] do
    match ts[k]!.text with
    | "<indent>" => depth := depth+1
    | "<dedent>" => if depth == 0 then return some k else depth := depth-1
    | _ => pure ()
  return none

/-- Literal tables can contain their own newlines. The first indent
    after the selector and its matching dedent delimit the body. -/
def loop? (ts : Array Token) (i : Nat) : Option Loop := do
  guard (ts[i]?.any (·.text == "static") && (i == 0 || marker ts[i-1]!))
  guard (ts[i+1]?.any fun t => t.text == "for" || t.text == "expand")
  let (b,s) ← (Pass.finish (Frame.Family.binders true <* expect "in") {path := "",tokens := ts,pos := i+2}).toOption
  let start := if ts[s.pos]?.any (·.text == "[") then Frame.Template.bracketEnd ts s.pos 0 else s.pos
  for j in [start:ts.size] do
    if marker ts[j]! then
      guard (ts[j]!.text == "<newline>" && ts[j+1]?.any (·.text == "<indent>"))
      let first := j+2
      return ⟨first, ← close? ts first, b.names.filter (· != "_")⟩
  none

def loops (ts : Array Token) := (List.range ts.size).filterMap (loop? ts)

def active (outer : Array String) (scopes : List Loop) (i : Nat) :=
  outer ++ (scopes.flatMap fun s => if s.first ≤ i ∧ i < s.stop then s.names.toList else []).toArray

theorem active_iff : key ∈ active outer (loops ts) i ↔
    key ∈ outer ∨ ∃ s, (∃ j < ts.size, loop? ts j = some s) ∧ s.first ≤ i ∧ i < s.stop ∧ key ∈ s.names := by
  simp only [active,Array.mem_append,Array.mem_toArray,List.mem_flatMap,loops,List.mem_filterMap,List.mem_range]
  refine or_congr Iff.rfl (exists_congr fun s => and_congr Iff.rfl ?_)
  simp [and_assoc]

/-- Only an unbraced formal supplies a bare word. Every hole in a
    joined word must name a visible syntax input. -/
def Bound (names : Array String) (xs : Array Token) (i j : Nat) :=
  if j = i+1 then xs[i]!.text ∈ names else
    ∀ k ∈ List.range' i (j-i), xs[k]!.text = "{" →
      xs[k+1]!.text ∈ names ∨ ("{" ++ xs[k+1]!.text ++ "}") ∈ names

instance : Decidable (Bound ns xs i j) := by unfold Bound; infer_instance

private def keywords (ns : Nat → Array String) (xs : Array Token) (i : Nat) (acc : List Token) :=
  if _live : i < xs.size then
    let p := entry xs i
    keywords ns xs p.1 (if Bound (ns i) xs i p.1 then p.2 :: acc else acc)
  else acc
termination_by xs.size-i
decreasing_by have := progress _live; omega

private theorem selected (member : w ∈ keywords ns xs i acc) :
    w ∈ acc ∨ ∃ j k, Entry xs j k w ∧ Bound (ns j) xs j k := by
  rw [keywords] at member
  split at member
  · rename_i live
    obtain ⟨j,t,e⟩ := Entry.exists_ xs live
    simp only [e.read] at member
    obtain mem | sel := selected member
    · split at mem
      · rename_i ok
        rcases List.mem_cons.mp mem with rfl | rest
        · exact .inr ⟨_,_,e,ok⟩
        · exact .inl rest
      · exact .inl mem
    · exact .inr sel
  · exact .inl member
termination_by xs.size-i
decreasing_by have := e.bounds; omega

def covers (last : Bool) (t w : Token) :=
  t.line == w.line && w.column ≤ t.column &&
    (if last then t.endColumn == w.endColumn else t.endColumn < w.endColumn)

def scope (ambient : Option (Array String)) (xs : List Token) (base := vocabulary) : Vocabulary Token :=
  match ambient with
  | none => base
  | some ns =>
    let words := keywords (active ns (loops xs.toArray)) xs.toArray 0 []
    { base with
      token := fun kind t => match kind with
        | "KEYWORD-PART" => !marker t && words.any (covers false t)
        | "KEYWORD-END" => !marker t && words.any (covers true t)
        | _ => base.token kind t }

/-- Locate a keyword token in the same maximal word read by the
    template lexer and recover the bindings at its first token. -/
theorem keyword_origin (last : Bool)
    (h : (scope (some names) xs base).token (if last then "KEYWORD-END" else "KEYWORD-PART") t) :
    ∃ i j w, Entry xs.toArray i j w ∧ Bound (active names (loops xs.toArray) i) xs.toArray i j ∧ covers last t w := by
  have found : (keywords (active names (loops xs.toArray)) xs.toArray 0 []).any (covers last t) := by
    cases last <;> exact (Bool.and_eq_true_iff.mp h).2
  obtain ⟨w,mem,place⟩ := List.any_eq_true.mp found
  obtain ⟨i,j,e,b⟩ := (selected mem).resolve_left (by simp)
  exact ⟨i,j,w,e,b,place⟩

end ViveProofs.Grammar.Layout.Template
