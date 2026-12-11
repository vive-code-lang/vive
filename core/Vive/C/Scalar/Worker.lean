-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier.Distinct
import Vive.C.Scalar.Worker.Labels
import Vive.C.Scalar.Worker.Statements

/-!
# Scalar C workers

The function returns a bool. Integer parameters are passed by value or
by restricted pointer. Uninitialized local declarations precede the
entry jump. Every labeled block ends with a jump or return. One step
executes a complete C block, including any nested automatic storage.
-/

namespace Vive.C.Scalar

namespace Parser

private def blocks (readBlock : Tokens → Option (B × Tokens)) : Nat → Tokens → Option (List (String × B))
  | _,[.symbol "}"] => some []
  | n+1,.name label :: .symbol ":" :: tail => do
    guard (Lexer.identifier label)
    let (b,rest) ← readBlock tail
    return (label,b) :: (← blocks readBlock n rest)
  | _,_ => none

def labelledBlocks (read : Tokens → Option (B × Tokens)) (ts : Tokens) := blocks read ts.length ts

/-- The typed declaration grammar for a worker. A mixed worker can
    reuse the same lexer, entry and labeled block reader. -/
structure Declarations (V : Type) where
  signature : Tokens → Option (String × List V × Tokens)
  locals : Tokens → List V × Tokens
  name : V → String

private def scalarDecls : Declarations Variable := ⟨boolSignature .restricted,localDecls,Variable.name⟩

abbrev Prologue (V P : Type) := List V → Tokens → Option (P × Tokens)

structure Beginning (V P : Type) where
  name : String
  args : List V
  locals : List V
  check : P
  entry : String
  rest : Tokens

def beginning (pre : Prologue V P) (decls : Declarations V) (ts : Tokens) : Option (Beginning V P) := do
  let .name "static" :: .name "inline" :: ts := ts | none
  let (name,args,.symbol "{" :: rest) ← decls.signature ts | none
  let (vars,rest) := decls.locals rest
  let (head,rest) ← pre args rest
  let (first,rest) ← jump rest
  return ⟨name,args,vars,head,first,rest⟩

private def definition? (decls : Declarations V) (contents : List V → Tokens → Option (Contents B V))
    (pre : Prologue V P) (ts : Tokens) : Option (Worker B V × P) := do
  let start ← beginning pre decls ts
  let (scope,body) ← contents (start.args ++ start.locals) start.rest
  return (⟨start.name,start.args,start.locals ++ scope,start.entry,body,[]⟩,start.check)

private def declared (ts : Tokens) (row : Worker B V × P) :=
  ({row.1 with helpers := WordHelper.references ts},row.2)

def readWith (pre : Prologue V P) (decls : Declarations V) (entries : List V → Tokens → Option (Contents B V))
    (text : String) (expand : Tokens → Tokens) (lex : String → Option Tokens) : Option (Worker B V × P) :=
  let w := (lex text).bind fun ts => (definition? decls entries pre (expand ts)).map (declared ts)
  w.filter fun (worker,_) => allDistinct (worker.vars.map decls.name) && allDistinct (worker.blocks.map Prod.fst)

theorem uniqueWith (h : readWith pre decls entries text expand lex = some row) :
    (row.1.vars.map decls.name).Nodup ∧ (row.1.blocks.map Prod.fst).Nodup := by
  simpa [allDistinct_iff] using (Option.filter_eq_some.mp h).2

def readFunction (decls : Declarations V) (entries : List V → Tokens → Option (Contents B V))
    (text : String) (expand : Tokens → Tokens := id) (lex := Lexer.functionTokens) : Option (Worker B V) :=
  (readWith (fun _ ts => some ((),ts)) decls entries text expand lex).map Prod.fst

/-- Read a prologue against the declared parameters before the entry
    jump. The returned worker and prologue come from one definition. -/
def parseWorkerParts (decls : Declarations V) (pre : Prologue V P) (readBlock : Tokens → Option (B × Tokens))
    (text : String) (lex := Lexer.functionTokens) : Option (Worker B V × P) :=
  readWith pre decls (fun _ ts => (labelledBlocks readBlock ts).map ([],·)) text id lex

/-- The statement grammar can resolve identifiers in the original
    parameter and local declaration order. -/
def parseWorkerIn (decls : Declarations V) (readBlock : List V → Tokens → Option (B × Tokens))
    (text : String) (expand : Tokens → Tokens := id) (lex := Lexer.functionTokens) : Option (Worker B V) :=
  readFunction decls (fun vars ts => (labelledBlocks (readBlock vars) ts).map ([],·)) text expand lex

def parseWorkerAs (decls : Declarations V) (readBlock : Tokens → Option (B × Tokens))
    (text : String) (expand : Tokens → Tokens := id) (lex := Lexer.functionTokens) : Option (Worker B V) :=
  parseWorkerIn decls (fun _ => readBlock) text expand lex

/-- Parse the complete definition, including its signature, prologue
    and labels. The ordinary scalar profile has one fallthrough-free
    function with uniquely named variables and control labels. -/
def parseWorkerWith (readBlock : Tokens → Option (B × Tokens)) (text : String) (expand : Tokens → Tokens := id) :
    Option (Worker B) :=
  parseWorkerAs scalarDecls readBlock text expand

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
  obtain ⟨tokens,input,get⟩ := Option.bind_eq_some.mp (Option.filter_eq_some.mp read).1
  obtain ⟨found,part,rfl⟩ := Option.map_eq_some'.mp get
  obtain ⟨start,head,labels⟩ := Option.bind_eq_some.mp part
  obtain ⟨⟨scope,body⟩,contents,ok⟩ := Option.bind_eq_some.mp labels
  cases Option.some.inj ok
  exact ⟨tokens,start,scope,input,head,contents⟩

theorem referencesWith (read : readWith pre decls entries text expand lex = some row) :
    ∃ ts, lex text = some ts ∧ row.1.helpers = WordHelper.references ts := by
  obtain ⟨ts,hit,got⟩ := Option.bind_eq_some.mp (Option.filter_eq_some.mp read).1
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some'.mp got
  exact ⟨ts,hit,rfl⟩

theorem helper_referencesParts (read : parseWorkerParts decls pre readBlock text lex = some row) :
    ∃ ts, lex text = some ts ∧ row.1.helpers = WordHelper.references ts :=
  referencesWith read

theorem readFunction_references (read : readFunction decls entries text expand lex = some w) :
    ∃ ts, lex text = some ts ∧ w.helpers = WordHelper.references ts := by
  obtain ⟨_,hit,rfl⟩ := Option.map_eq_some'.mp read
  exact referencesWith hit

theorem helper_referencesIn (read : parseWorkerIn decls readBlock text expand lex = some w) :
    ∃ ts, lex text = some ts ∧ w.helpers = WordHelper.references ts :=
  readFunction_references read

theorem helper_referencesWith (read : parseWorkerWith readBlock text expand = some w) :
    ∃ ts, Lexer.functionTokens text = some ts ∧ w.helpers = WordHelper.references ts :=
  readFunction_references read

theorem helper_references (read : parseWorker text = some w) :
    ∃ ts, Lexer.functionTokens text = some ts ∧ w.helpers = WordHelper.references ts := by
  obtain ⟨p,raw,rfl⟩ := Option.map_eq_some'.mp read
  rw [← (Control.valid p).helpers]
  exact readFunction_references raw

end Parser

inductive Status where
  | running (state : Exit)
  | returned (ok : Bool) (store : Store)
  | undefined

def Worker.step (w : Worker) (addr : Address) (state : Exit) (helpers : Helpers := .specified) : Status :=
  match w.fetch state.label with
  | none | some (.call _) => .undefined
  | some (.ret ok) => .returned ok state.store
  | some (.transfer b) =>
    match b.exec addr state.store helpers with
    | none => .undefined
    | some out => .running out

def Worker.run (w : Worker) (addr : Address) (fuel : Nat) (state : Exit) (helpers : Helpers := .specified) : Status :=
  match fuel with
  | 0 => .running state
  | n+1 =>
    match w.step addr state helpers with
    | .running out => w.run addr n out helpers
    | other => other

def runWorker (text : String) (addr : Address) (fuel : Nat) (store : Store) (helpers : Helpers := .specified)
    (read := Parser.parseWorker) : Status :=
  match read text with
  | some w => w.run addr fuel ⟨w.entry,store⟩ helpers
  | none => .undefined

end Vive.C.Scalar
