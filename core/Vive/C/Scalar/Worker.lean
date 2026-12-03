-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Invocation

/-!
# Scalar C workers

The function returns a bool. Integer parameters are passed by value or
by restricted pointer. Uninitialized local declarations precede the
entry jump. Every labeled block ends with a jump or return. One step
executes a complete C block, including any nested automatic storage.
-/

namespace Vive.C.Scalar

inductive Block where
  | call (site : Invocation)
  | transfer (fragment : Fragment)
  | ret (ok : Bool)
  deriving DecidableEq, Repr

/-- A parsed worker whose labels carry blocks in the selected statement grammar. -/
structure Worker (B : Type := Block) where
  name : String
  params : List Variable
  locals : List Variable
  entry : String
  blocks : List (String × B)
  shifts : List SignedShift.Key := []
  deriving DecidableEq, Repr

def Worker.vars (w : Worker B) := w.params ++ w.locals
def Worker.fetch (w : Worker B) (label : String) := w.blocks.lookup label

/-- Each live automatic object in a call gets a distinct cell. -/
def Worker.address (w : Worker B) : Address := (w.vars.map Variable.place).idxOf
def Worker.storage (w : Worker B) (xs : List Int) : Store :=
  fun i => (w.vars[i]?).map fun v => ⟨v.ty, xs[i]?, true⟩

namespace Parser

private def block : Tokens → Option (Block × Tokens)
  | .name "return" :: .name "true" :: .symbol ";" :: rest => some (.ret true,rest)
  | .name "return" :: .name "false" :: .symbol ";" :: rest => some (.ret false,rest)
  | rest => do
    if let some (site,tail) := invocation rest then return (.call site,tail)
    let (f,tail) ← fragment rest
    return (.transfer f,tail)

private def blocks (readBlock : Tokens → Option (B × Tokens)) : Nat → Tokens → Option (List (String × B))
  | _,[.symbol "}"] => some []
  | n+1,.name label :: .symbol ":" :: tail => do
    guard (Lexer.identifier label)
    let (b,rest) ← readBlock tail
    return (label,b) :: (← blocks readBlock n rest)
  | _,_ => none

private def definition? (readBlock : Tokens → Option (B × Tokens)) (ts : Tokens) : Option (Worker B) := do
  let .name "static" :: .name "inline" :: ts := ts | none
  let (name,args,.symbol "{" :: rest) ← boolSignature .restricted ts | none
  let (vars,rest) := localDecls rest
  let (first,rest) ← jump rest
  let body ← blocks readBlock rest.length rest
  return ⟨name,args,vars,first,body,[]⟩

private def declared (ts : Tokens) (w : Worker B) :=
  {w with shifts := SignedShift.references ts}

/-- Parse the complete definition, including its signature, prologue
    and labels. The ordinary scalar profile has one fallthrough-free
    function with uniquely named variables and control labels. -/
def parseWorkerWith (readBlock : Tokens → Option (B × Tokens)) (text : String) (expand : Tokens → Tokens := id) :
    Option (Worker B) :=
  let w := (Lexer.functionTokens text).bind fun ts => (definition? readBlock (expand ts)).map (declared ts)
  w.filter fun worker => decide ((worker.vars.map Variable.name).Nodup ∧ (worker.blocks.map Prod.fst).Nodup)

def parseWorker (text : String) : Option Worker := parseWorkerWith block text

theorem shift_references (read : parseWorkerWith readBlock text expand = some w) :
    ∃ ts, Lexer.functionTokens text = some ts ∧ w.shifts = SignedShift.references ts := by
  obtain ⟨ts,hit,got⟩ := Option.bind_eq_some.mp (Option.filter_eq_some.mp read).1
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some'.mp got
  exact ⟨ts,hit,rfl⟩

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

def runWorker (text : String) (addr : Address) (fuel : Nat) (store : Store) (helpers : Helpers := .specified) : Status :=
  match Parser.parseWorker text with
  | some w => w.run addr fuel ⟨w.entry,store⟩ helpers
  | none => .undefined

end Vive.C.Scalar
