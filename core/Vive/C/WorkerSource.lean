-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Worker
import Vive.C.Service.Body.Parser.Selection
import Vive.C.Service.Runtime.Parser.Source

/-! Locate a labelled block in the active C function. Match the
whole formal list against the planned homes. The shared runtime reader
takes the complete brace-enclosed definition before scanning labels. -/
namespace Vive.C.WorkerSource
open Scalar (Tokens)
abbrev Labels := List (String × Tokens)

private def qualifiers := ["static inline ","static __attribute__((cold, noinline)) ","static __attribute__((noinline)) ",""]

def tokensAt (lines : List String) (signature : String) : Option Tokens :=
  qualifiers.findSome? fun q => do
    let head := q ++ signature ++ " {"
    let ts ← Service.Runtime.Parser.chunk lines head
    Scalar.Header.consume head ts

def functionAt (profile : Service.Profile) (raw signature : String) : Option Labels := do
  let source ← if raw.contains '#' then Service.Body.Parser.original profile raw else some raw
  let body ← tokensAt (source.splitOn "\n") signature
  let packet := fun ts => Objects.Parser.packet ts
  let (_,rest) ← packet body
  let blocks ← Scalar.Parser.labelledBlocks packet rest
  guard (blocks.map Prod.fst).Nodup
  return blocks

def definition (texts : List String) (signature : String) :=
  texts.find? fun text => (text.splitOn (signature ++ " {")).length > 1

def fromLabels (parse : Tokens → Option α) (labels : Labels) (label : String) := (labels.lookup label).bind parse

def labelsAt (texts : List String) (profile : Service.Profile) (signature : String) :=
  (definition texts signature).bind (functionAt profile · signature)

def readAt (parse : Tokens → Option α) (texts : List String) (profile : Service.Profile) (signature label : String) :=
  (labelsAt texts profile signature).bind (fromLabels parse · label)

theorem origin {parse : Tokens → Option α} {label : String} (chosen : readAt parse texts profile signature label = some b) :
    ∃ text ∈ texts, ∃ labels tokens, functionAt profile text signature = some labels ∧
      labels.lookup label = some tokens ∧ parse tokens = some b := by
  obtain ⟨labels,ls,h⟩ := Option.bind_eq_some.mp chosen
  obtain ⟨text,defn,f⟩ := Option.bind_eq_some.mp ls
  obtain ⟨ts,l,h⟩ := Option.bind_eq_some.mp h
  exact ⟨text,List.mem_of_find?_eq_some defn,labels,ts,f,l,h⟩

theorem plain (h : raw.contains '#' = false) (p q : Service.Profile) :
    functionAt p raw sig = functionAt q raw sig := by simp [functionAt,h]

end Vive.C.WorkerSource
