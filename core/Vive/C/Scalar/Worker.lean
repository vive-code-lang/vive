-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

/-- The typed declaration grammar for a worker. A mixed worker can
    reuse the same lexer, entry and labeled block reader. -/
structure Declarations (V : Type) where
  signature : Tokens → Option (String × List V × Tokens)
  locals : Tokens → List V × Tokens
  name : V → String

private def scalarDecls : Declarations Variable := ⟨boolSignature .restricted,localDecls,Variable.name⟩

private def definition? (decls : Declarations V) (contents : List V → Tokens → Option (Contents B V))
    (ts : Tokens) : Option (Worker B V) := do
  let .name "static" :: .name "inline" :: ts := ts | none
  let (name,args,.symbol "{" :: rest) ← decls.signature ts | none
  let (vars,rest) := decls.locals rest
  let (first,rest) ← jump rest
  let (scope,body) ← contents (args ++ vars) rest
  return ⟨name,args,vars ++ scope,first,body,[]⟩

private def declared (ts : Tokens) (w : Worker B V) :=
  {w with helpers := WordHelper.references ts}

private def readFunction (decls : Declarations V) (entries : List V → Tokens → Option (Contents B V))
    (text : String) (expand : Tokens → Tokens := id) (lex := Lexer.functionTokens) : Option (Worker B V) :=
  let w := (lex text).bind fun ts => (definition? decls entries (expand ts)).map (declared ts)
  w.filter fun worker => decide ((worker.vars.map decls.name).Nodup ∧ (worker.blocks.map Prod.fst).Nodup)

/-- The statement grammar can resolve identifiers in the original
    parameter and local declaration order. -/
def parseWorkerIn (decls : Declarations V) (readBlock : List V → Tokens → Option (B × Tokens))
    (text : String) (expand : Tokens → Tokens := id) (lex := Lexer.functionTokens) : Option (Worker B V) :=
  readFunction decls (fun vars ts => (blocks (readBlock vars) ts.length ts).map ([],·)) text expand lex

def parseWorkerAs (decls : Declarations V) (readBlock : Tokens → Option (B × Tokens))
    (text : String) (expand : Tokens → Tokens := id) (lex := Lexer.functionTokens) : Option (Worker B V) :=
  parseWorkerIn decls (fun _ => readBlock) text expand lex

/-- Parse the complete definition, including its signature, prologue
    and labels. The ordinary scalar profile has one fallthrough-free
    function with uniquely named variables and control labels. -/
def parseWorkerWith (readBlock : Tokens → Option (B × Tokens)) (text : String) (expand : Tokens → Tokens := id) :
    Option (Worker B) :=
  parseWorkerAs scalarDecls readBlock text expand

/-- Read the physical C labels and transfers, including infinite loops. -/
def parsePhysical (text : String) : Option Worker :=
  readFunction scalarDecls physicalBody text

/-- Project the physical graph to labels used by the source certificate.
    If projection fails, `Control.choose` selects the original graph. -/
def parseWorker (text : String) := (parsePhysical text).map Control.normalized

theorem unique (h : parseWorker text = some w) : (w.vars.map Variable.name).Nodup := by
  obtain ⟨p,hit,rfl⟩ := Option.map_eq_some'.mp h
  have raw := (of_decide_eq_true (Option.filter_eq_some.mp hit).2).1
  rw [Worker.vars,← (Control.valid p).params, ← (Control.valid p).locals]
  exact raw

private theorem references (read : readFunction decls entries text expand = some w) :
    ∃ ts, Lexer.functionTokens text = some ts ∧ w.helpers = WordHelper.references ts := by
  obtain ⟨ts,hit,got⟩ := Option.bind_eq_some.mp (Option.filter_eq_some.mp read).1
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some'.mp got
  exact ⟨ts,hit,rfl⟩

theorem helper_referencesIn (read : parseWorkerIn decls readBlock text expand = some w) :
    ∃ ts, Lexer.functionTokens text = some ts ∧ w.helpers = WordHelper.references ts :=
  references read

theorem helper_referencesWith (read : parseWorkerWith readBlock text expand = some w) :
    ∃ ts, Lexer.functionTokens text = some ts ∧ w.helpers = WordHelper.references ts :=
  references read

theorem helper_references (read : parseWorker text = some w) :
    ∃ ts, Lexer.functionTokens text = some ts ∧ w.helpers = WordHelper.references ts := by
  obtain ⟨p,raw,rfl⟩ := Option.map_eq_some'.mp read
  rw [← (Control.valid p).helpers]
  exact references raw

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
