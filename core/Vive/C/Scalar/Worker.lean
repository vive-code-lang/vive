-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Function

/-!
# Scalar C workers

The function returns a bool. Integer parameters are passed by value or
by restricted pointer. Uninitialized local declarations precede the
entry jump. Every labeled block ends with a jump or return. One step
executes a complete C block, including any nested automatic storage.
-/

namespace Vive.C.Scalar

inductive Block where
  | transfer (fragment : Fragment)
  | ret (ok : Bool)
  deriving DecidableEq, Repr

structure Worker where
  name : String
  params : List Variable
  locals : List Variable
  entry : String
  blocks : List (String × Block)
  deriving DecidableEq, Repr

def Worker.vars (w : Worker) := w.params ++ w.locals
def Worker.fetch (w : Worker) (label : String) := w.blocks.lookup label

/-- Each live automatic object in a call gets a distinct cell. -/
def Worker.address (w : Worker) : Address := (w.vars.map Variable.place).idxOf
def Worker.storage (w : Worker) (xs : List Int) : Store :=
  fun i => (w.vars[i]?).map fun v => ⟨v.ty, xs[i]?, true⟩

namespace Parser

private def block : Tokens → Option (Block × Tokens)
  | .name "return" :: .name "true" :: .symbol ";" :: rest => some (.ret true,rest)
  | .name "return" :: .name "false" :: .symbol ";" :: rest => some (.ret false,rest)
  | rest => do
    let (f,tail) ← fragment rest
    return (.transfer f,tail)

private def blocks : Nat → Tokens → Option (List (String × Block))
  | _,[.symbol "}"] => some []
  | n+1,.name label :: .symbol ":" :: tail => do
    guard (Lexer.identifier label)
    let (b,rest) ← block tail
    return (label,b) :: (← blocks n rest)
  | _,_ => none

private def definition? (text : String) : Option Worker := do
  let .name "static" :: .name "inline" :: ts ← Lexer.functionTokens text | none
  let (name,args,.symbol "{" :: rest) ← boolSignature .restricted ts | none
  let (vars,rest) := localDecls rest
  let (first,rest) ← jump rest
  let body ← blocks rest.length rest
  return ⟨name,args,vars,first,body⟩

/-- Parse the complete definition, including its signature, prologue
    and labels. The ordinary scalar profile has one fallthrough-free
    function with uniquely named variables and control labels. -/
def parseWorker (text : String) : Option Worker :=
  (definition? text).filter fun w => decide ((w.vars.map Variable.name).Nodup ∧ (w.blocks.map Prod.fst).Nodup)

end Parser

inductive Status where
  | running (state : Exit)
  | returned (ok : Bool) (store : Store)
  | undefined

def Worker.step (w : Worker) (addr : Address) (state : Exit) (helpers : Helpers := .specified) : Status :=
  match w.fetch state.label with
  | none => .undefined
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
