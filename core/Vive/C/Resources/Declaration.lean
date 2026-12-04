-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Fragments

/-! A generated declaration section contains several typedefs and
helper functions. Separate complete top-level declarations while
retaining every token in its original order. -/
namespace Vive.C.Resources

open Scalar (Tokens Token)

private def scan (decl : Bool) (depth : Nat) (seen : Tokens) : Tokens → List Tokens
  | [] => if seen.isEmpty then [] else [seen.reverse]
  | t :: ts =>
    let isType := decl || t == .name "typedef"
    if (depth == 0 && t == .symbol ";") || (!isType && depth == 1 && t == .symbol "}") then
      (t :: seen).reverse :: scan false 0 [] ts
    else
      let d := if t == .symbol "{" then depth+1 else if t == .symbol "}" then depth-1 else depth
      scan isType d (t :: seen) ts

def chunks := scan false 0 []

private theorem flatten (ts : Tokens) (decl : Bool) (depth : Nat) (seen : Tokens) :
    (scan decl depth seen ts).flatten = seen.reverse ++ ts := by
  induction ts generalizing decl depth seen with
  | nil => cases seen <;> simp [scan]
  | cons t ts ih =>
    rw [scan]
    split <;> simp [ih,List.append_assoc]

private def split_ (text : String) := (fragments text).flatMap fun region => ((Scalar.Lexer.tokenize region).map chunks).getD []

def sections (texts : List String) := texts.flatMap split_

structure Location where
  block : Nat
  ordinal : Nat
  deriving Repr,DecidableEq

def locate (texts : List String) := texts.zipIdx.flatMap fun (text,block) =>
  (split_ text).zipIdx.map fun (part,ordinal) => (part,Location.mk block ordinal)

def Location.get? (ts : List String) (ref : Location) : Option Tokens := do
  let text ← ts[ref.block]?
  (split_ text)[ref.ordinal]?

theorem located (hit : (part,ref) ∈ locate texts) : Location.get? texts ref = some part := by
  obtain ⟨⟨text,i⟩,entry,source⟩ := List.mem_flatMap.mp hit
  obtain ⟨⟨tokens,j⟩,valid,seen⟩ := List.mem_map.mp source
  have first : texts[i]? = some text := List.mem_zipIdx_iff_getElem?.mp entry
  have second : (split_ text)[j]? = some tokens := List.mem_zipIdx_iff_getElem?.mp valid
  cases seen
  simp [Location.get?,first,second]

theorem in_section (hit : Location.get? texts ref = some part) : part ∈ sections texts := by
  obtain ⟨text,header,body⟩ := Option.bind_eq_some.mp hit
  exact List.mem_flatMap.mpr ⟨text,List.mem_of_getElem? header,List.mem_of_getElem? body⟩

theorem included (member : part ∈ sections texts) :
    ∃ block ∈ texts, ∃ text ∈ fragments block, ∃ before after_, Scalar.Lexer.tokenize text = some (before ++ part ++ after_) := by
  obtain ⟨block,part_,region⟩ := List.mem_flatMap.mp member
  obtain ⟨text,found,own⟩ := List.mem_flatMap.mp region
  cases eq : Scalar.Lexer.tokenize text with
  | none => simp [eq] at own
  | some ts =>
    simp only [eq,Option.map_some,Option.getD_some] at own
    change part ∈ chunks ts at own
    obtain ⟨xs,ys,split_⟩ := List.append_of_mem own
    have same : (chunks ts).flatten = ts := flatten ts false 0 []
    refine ⟨block,part_,text,found,xs.flatten,ys.flatten,?_⟩
    rw [eq,←same,split_]
    simp [List.append_assoc]

end Vive.C.Resources
