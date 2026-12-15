-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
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
    let ts ← Service.Runtime.Parser.chunk lines head Service.Body.Parser.tokens
    Scalar.Header.consume head ts

structure Function where
  prologue : Tokens
  labels : Labels

/-- Recognize starts that cannot declare a variable in the loop scope.
    A temporary declared inside a compound stays in that compound. -/
private def statementHead : Tokens → Bool
  | .name "if" :: _ | .name "else" :: _ | .name "goto" :: _ | .name "continue" :: _
  | .name "return" :: _ | .name "for" :: _ | .symbol ";" :: _ | .symbol "{" :: _
  | .symbol "(" :: _ | .symbol "*" :: _ | .name _ :: .symbol "=" :: _
  | .name _ :: .symbol "." :: _ | .name _ :: .symbol "[" :: _
  | .name _ :: .symbol "(" :: .symbol "&" :: _ => true
  | _ => false

private def loopLabels? (ts : Tokens) : Option Labels := do
  let body ← Scalar.Parser.loopHeader? ts
  let read := fun xs => Objects.Parser.packetWith statementHead xs
  let (_,rest) ← read body
  Scalar.Parser.labelledBlocks read rest

private def exposeLoops : Fuel → Labels → Labels
  | .done,rows => rows
  | .more next,rows => rows.flatMap fun row =>
    match loopLabels? row.2 with
    | none => [row]
    | some nested => row :: exposeLoops (next ()) nested

private def parseBlocks (signature source : String) : Option Function := do
  let body ← tokensAt (Source.Rows.fields source).toList signature
  let packet := fun ts => Objects.Parser.packet ts
  let (prologue,rest) ← packet body
  let blocks ← Scalar.Parser.labelledBlocks packet rest
  let blocks := exposeLoops (.length rest) blocks
  guard (allDistinct (blocks.map Prod.fst))
  return ⟨prologue,blocks⟩

def parse (profile : Service.Profile) (raw signature : String) : Option Function :=
  (if raw.contains '#' then Service.Body.Parser.original profile raw else some raw).bind (parseBlocks signature)

def functionAt (profile : Service.Profile) (raw signature : String) := (parse profile raw signature).map Function.labels

def definition (texts : List String) (signature : String) :=
  texts.find? fun text => (text.splitOn (signature ++ " {")).length > 1

def locate (texts : List String) (profile : Service.Profile) (sig : String) :=
  (definition texts sig).bind (parse profile · sig)

theorem located (hit : locate texts profile sig = some fn) :
    ∃ text ∈ texts, parse profile text sig = some fn := by
  obtain ⟨text,defn,found⟩ := Option.bind_eq_some.mp hit
  exact ⟨text,List.mem_of_find?_eq_some defn,found⟩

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

theorem parse_plain (h : raw.contains '#' = false) (p q : Service.Profile) :
    parse p raw sig = parse q raw sig := by simp [parse,h]

theorem plain (h : raw.contains '#' = false) (p q : Service.Profile) :
    functionAt p raw sig = functionAt q raw sig := congrArg (Option.map Function.labels) (parse_plain h p q)

private abbrev Checked (sig : String) (P : Option Function → Prop) :=
  Std.DHashMap (Option String) fun source => PLift (P (source.bind (parseBlocks sig)))

/-- Check every preprocessing profile. Only exact matches of the selected
    source can share a parsed worker and its certificate. -/
def checkProfiles [Monad m] (raw sig : String) {P : Option Function → Prop}
    (check : Service.Profile → (fn : Option Function) → m (PLift (P fn))) :
    m (PLift (∀ profile, P (parse profile raw sig))) := do
  if same : raw.contains '#' = false then
    let proof ← check {} (parse {} raw sig)
    return ⟨fun p => by rw [parse_plain same p {}]; exact proof.down⟩
  else
    let lines := Service.Body.Parser.sourceLines raw
    let selected := fun p => Service.Body.Parser.fromLines p lines
    let visit (p : Service.Profile) : StateT (Checked sig P) m (PLift (P ((selected p).bind (parseBlocks sig)))) := do
      let source := selected p
      if let some proof := (← get).get? source then return proof
      let proof ← liftM (check p (source.bind (parseBlocks sig)))
      modify (·.insert source proof)
      return proof
    let all ← (Certification.all visit Service.Profile.all).run' {}
    return ⟨fun p => by
      rw [Bool.not_eq_false] at same
      rw [parse,if_pos same]
      exact all.down p p.listed⟩

end Vive.C.WorkerSource
