-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Parser

/-!
# Scalar C workers

The function returns a bool. Integer parameters are passed by value or
by restricted pointer. Uninitialized local declarations precede the
entry jump. Every labeled block ends with a jump or return. One step
executes a complete C block, including any nested automatic storage.
-/

namespace Vive.C.Scalar

structure Variable where
  ty : CType
  name : String
  pointer : Bool := false
  deriving DecidableEq, Repr

def Variable.place (v : Variable) : Place :=
  if v.pointer then .deref (.name v.name) else .name v.name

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

namespace Parser

private def variable? (param : Bool) : Tokens → Option (Variable × Tokens)
  | .name ty :: rest => do
    let t ← CType.parse? ty
    if let .symbol "*" :: .name "restrict" :: .name id :: tail := rest then
      guard (param && Lexer.identifier id)
      return (⟨t,id,true⟩,tail)
    let .name id :: tail := rest | none
    guard (Lexer.identifier id)
    return (⟨t,id,false⟩,tail)
  | _ => none

private def parameters : Nat → Tokens → Option (List Variable × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let (param,rest) ← variable? true ts
    match rest with
    | .symbol ")" :: tail => return ([param],tail)
    | .symbol "," :: tail =>
      let (params,tail) ← parameters n tail
      return (param :: params,tail)
    | _ => none

private def signature : Tokens → Option (String × List Variable × Tokens)
  | .name "static" :: .name "inline" :: .name "bool" :: .name id :: .symbol "(" :: rest => do
    guard (Lexer.identifier id)
    if let .name "void" :: .symbol ")" :: tail := rest then return (id,[],tail)
    let (params,tail) ← parameters rest.length rest
    return (id,params,tail)
  | _ => none

private def locals : Nat → Tokens → List Variable × Tokens
  | 0,ts => ([],ts)
  | n+1,ts =>
    match variable? false ts with
    | some (v,.symbol ";" :: tail) =>
      let (decls,tail) := locals n tail
      (v :: decls,tail)
    | _ => ([],ts)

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

/-- Parse the complete definition, including its signature, prologue
    and labels. The ordinary scalar profile has one fallthrough-free
    function with uniquely named variables and control labels. -/
def parseWorker (text : String) : Option Worker := do
  let (name,args,.symbol "{" :: rest) ← signature (← Lexer.tokenize text) | none
  let (vars,rest) := locals rest.length rest
  let (first,rest) ← jump rest
  let body ← blocks rest.length rest
  guard (((args ++ vars).map Variable.name).Nodup ∧ (body.map Prod.fst).Nodup)
  return ⟨name,args,vars,first,body⟩

end Parser

inductive Status where
  | running (state : Exit)
  | returned (ok : Bool) (store : Store)
  | undefined

def Worker.step (w : Worker) (addr : Address) (state : Exit) : Status :=
  match w.fetch state.label with
  | none => .undefined
  | some (.ret ok) => .returned ok state.store
  | some (.transfer b) =>
    match b.exec addr state.store with
    | none => .undefined
    | some out => .running out

def Worker.run (w : Worker) (addr : Address) : Nat → Exit → Status
  | 0,state => .running state
  | n+1,state =>
    match w.step addr state with
    | .running out => w.run addr n out
    | other => other

def runWorker (text : String) (addr : Address) (fuel : Nat) (store : Store) : Status :=
  match Parser.parseWorker text with
  | some w => w.run addr fuel ⟨w.entry,store⟩
  | none => .undefined

end Vive.C.Scalar
