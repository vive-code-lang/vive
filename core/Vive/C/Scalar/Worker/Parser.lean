-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier.Distinct
import Vive.C.Scalar.Worker.Labels
import Vive.C.Scalar.Worker.Statements

/-!
# Reading C workers

The declaration and block readers determine the worker profile.
All profiles use the same header, entry jump, name checks and helper
collection. Scalar workers can also project copied control labels.
-/

namespace Vive.C.Scalar.Parser

private def blocks (read : TokenReader B) (skipUnlabelled : Bool) : Fuel → Tokens → Option (List (String × B))
  | _,[.symbol "}"] => some []
  | .more next,.name label :: .symbol ":" :: tail => do
    guard (Lexer.identifier label)
    let (b,rest) ← read tail
    return (label,b) :: (← blocks read skipUnlabelled (next ()) rest)
  | .more next,ts => do
    guard skipUnlabelled
    let (_,rest) ← read ts
    blocks read skipUnlabelled (next ()) rest
  | .done,_ => none

def labelledBlocks (read : TokenReader B) (ts : Tokens) (skipUnlabelled := false) :=
  blocks read skipUnlabelled (.length ts) ts

abbrev Entries (V B : Type) := List V → Tokens → Option (Contents B V)

/-- Each block must end in a transfer. A service worker can also contain
    unreachable unlabelled blocks whose syntax must still be consumed. -/
def labelled (read : List V → TokenReader B) (skipUnlabelled := false) : Entries V B :=
  fun vars ts => (labelledBlocks (read vars) ts skipUnlabelled).map ([],·)

private def scalarDecls : Declarations Variable := ⟨boolSignature .restricted,localDecls,Variable.name⟩

abbrev Prologue (V P : Type) := List V → Tokens → Option (P × Tokens)

structure Beginning (V P : Type) where
  name : String
  args : List V
  locals : List V
  check : P
  entry : String
  rest : Tokens

/-- Resume after a profile has read its declarations and prologue. -/
def enter (name : String) (args locals : List V) (check : P) (ts : Tokens) : Option (Beginning V P) := do
  let (first,rest) ← jump ts
  return ⟨name,args,locals,check,first,rest⟩

def beginning (pre : Prologue V P) (decls : Declarations V) (ts : Tokens) : Option (Beginning V P) := do
  let .name "static" :: .name "inline" :: ts := ts | none
  let (name,args,.symbol "{" :: rest) ← decls.signature ts | none
  let (vars,rest) := decls.locals rest
  let (head,rest) ← pre args rest
  enter name args vars head rest

/-- Each grammar supplies the body and any additional locals.
    Keep the unexpanded definition for helper linkage. -/
def readBody (name : V → String) (entries : Entries V B) (source : Tokens)
    (start : Beginning V P) : Option (Worker B V × P) :=
  let rows := (entries (start.args ++ start.locals) start.rest).map fun (scope,body) =>
    (Worker.mk start.name start.args (start.locals ++ scope) start.entry body (WordHelper.references source),start.check)
  rows.filter fun (w,_) => allDistinct (w.vars.map name) && allDistinct (w.blocks.map Prod.fst)

def readTokensWith (pre : Prologue V P) (decls : Declarations V) (entries : Entries V B)
    (ts : Tokens) (expand : Tokens → Tokens := id) : Option (Worker B V × P) :=
  (beginning pre decls (expand ts)).bind (readBody decls.name entries ts)

def readTokens (decls : Declarations V) (entries : Entries V B) (ts : Tokens) : Option (Worker B V) :=
  (readTokensWith (fun _ ts => some ((),ts)) decls entries ts).map Prod.fst

def readWith (pre : Prologue V P) (decls : Declarations V) (entries : Entries V B)
    (text : String) (expand : Tokens → Tokens) (lex : String → Option Tokens) : Option (Worker B V × P) :=
  (lex text).bind fun ts => readTokensWith pre decls entries ts expand

theorem uniqueWith (h : readWith pre decls entries text expand lex = some row) :
    (row.1.vars.map decls.name).Nodup ∧ (row.1.blocks.map Prod.fst).Nodup := by
  obtain ⟨_,_,input⟩ := Option.bind_eq_some.mp h
  obtain ⟨_,_,parsed⟩ := Option.bind_eq_some.mp input
  simpa [allDistinct_iff] using (Option.filter_eq_some.mp parsed).2

def readFunction (decls : Declarations V) (entries : Entries V B)
    (text : String) (expand : Tokens → Tokens := id) (lex := Lexer.functionTokens) : Option (Worker B V) :=
  (readWith (fun _ ts => some ((),ts)) decls entries text expand lex).map Prod.fst

def parseWorkerAs (decls : Declarations V) (readBlock : TokenReader B)
    (text : String) (expand : Tokens → Tokens := id) (lex := Lexer.functionTokens) : Option (Worker B V) :=
  readFunction decls (labelled (fun _ => readBlock)) text expand lex

/-- Parse the complete definition, including its signature, prologue
    and unique labels. Every block ends in a transfer. Read any
    unreachable unlabelled block, such as a trailing refusal, in full. -/
def parseWorkerWith (readBlock : TokenReader B) (text : String) (expand : Tokens → Tokens := id) :
    Option (Worker B) :=
  readFunction scalarDecls (labelled (fun _ => readBlock) true) text expand

private def physical (text : String) (expand : Tokens → Tokens) :=
  readFunction scalarDecls physicalBody text expand

def parseWorkerExpanded (text : String) (expand : Tokens → Tokens) :=
  (physical text expand).map Control.normalized

/-- Read the physical C labels and transfers, including infinite loops. -/
def parsePhysical (text : String) : Option Worker :=
  physical text id

/-- Project the physical graph to labels used by the source certificate.
    If projection fails, `Control.choose` selects the original graph. -/
def parseWorker (text : String) := (parsePhysical text).map Control.normalized

theorem uniqueExpanded (h : parseWorkerExpanded text expand = some w) : (w.vars.map Variable.name).Nodup := by
  obtain ⟨p,hit,rfl⟩ := Option.map_eq_some'.mp h
  rw [Worker.vars,← (Control.valid p).params, ← (Control.valid p).locals]
  obtain ⟨_,read,rfl⟩ := Option.map_eq_some'.mp hit
  exact (uniqueWith read).1

theorem unique (h : parseWorker text = some w) : (w.vars.map Variable.name).Nodup :=
  uniqueExpanded (expand := id) h

theorem bodyWith (read : readWith pre decls entries text expand lex = some row) :
    ∃ tokens start locals, lex text = some tokens ∧ beginning pre decls (expand tokens) = some start ∧
      entries (start.args ++ start.locals) start.rest = some (locals,row.1.blocks) := by
  obtain ⟨tokens,input,get⟩ := Option.bind_eq_some.mp read
  obtain ⟨start,head,labels⟩ := Option.bind_eq_some.mp get
  obtain ⟨⟨scope,body⟩,contents,rfl⟩ := Option.map_eq_some'.mp (Option.filter_eq_some.mp labels).1
  exact ⟨tokens,start,scope,input,head,contents⟩

theorem referencesWith (read : readWith pre decls entries text expand lex = some row) :
    ∃ ts, lex text = some ts ∧ row.1.helpers = WordHelper.references ts := by
  obtain ⟨ts,hit,got⟩ := Option.bind_eq_some.mp read
  obtain ⟨_,_,labels⟩ := Option.bind_eq_some.mp got
  obtain ⟨⟨_,_⟩,_,rfl⟩ := Option.map_eq_some'.mp (Option.filter_eq_some.mp labels).1
  exact ⟨ts,hit,rfl⟩

theorem readFunction_references (read : readFunction decls entries text expand lex = some w) :
    ∃ ts, lex text = some ts ∧ w.helpers = WordHelper.references ts := by
  obtain ⟨_,hit,rfl⟩ := Option.map_eq_some'.mp read
  exact referencesWith hit

theorem helper_referencesWith (read : parseWorkerWith readBlock text expand = some w) :
    ∃ ts, Lexer.functionTokens text = some ts ∧ w.helpers = WordHelper.references ts :=
  readFunction_references read

theorem helper_references (read : parseWorker text = some w) :
    ∃ ts, Lexer.functionTokens text = some ts ∧ w.helpers = WordHelper.references ts := by
  obtain ⟨p,raw,rfl⟩ := Option.map_eq_some'.mp read
  rw [← (Control.valid p).helpers]
  exact readFunction_references raw

end Vive.C.Scalar.Parser
