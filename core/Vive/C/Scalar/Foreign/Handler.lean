-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Invocation

/-!
# The scalar C adapter for an external provider

Read the complete static inline function, from its parameter list to
its return. Inputs load formal objects. Outputs pass addresses of
distinct fresh word locals. Each branch copies from some of these
staged cells into distinct parameter objects. Identify a stage by its
position in the external call after resolving the actual local name.
-/
namespace Vive.C.Scalar.Foreign

abbrev Copies := List (Nat × Nat)

structure Handler where
  name : String
  params : List Variable
  symbol : String
  operands : List (Option Nat)
  success : Copies
  refusal : Copies
  deriving Repr

def Handler.writes (h : Handler) (ok : Bool) : Copies := if ok then h.success else h.refusal

namespace Parser

def operand (params locals : List Variable) (arg : Actual) : Option (Option Nat) := do
  if arg.pointer then
    guard (locals.any fun v => v.place == arg.place)
    return none
  return some (← params.findIdx? fun v => v.place == arg.place)

def copy (params : List Variable) (host : List Actual) (ts : Tokens) : Option ((Nat × Nat) × Tokens) := do
  let (.outer dest,.symbol "=" :: rest) ← Scalar.Parser.object {} ts | none
  let (.outer src,.symbol ";" :: tail) ← Scalar.Parser.object {} rest | none
  let i ← params.findIdx? fun v => v.pointer && v.place == dest
  let j ← host.findIdx? fun a => a.pointer && a.place == src
  return ((i,j),tail)

def branch (params : List Variable) (actuals : List Actual) : Nat → Tokens → Option (Copies × Tokens)
  | _,.symbol "}" :: ts => some ([],ts)
  | n+1,ts => do
    let (head,tail) ← copy params actuals ts
    let (body,rest) ← branch params actuals n tail
    return (head :: body,rest)
  | _,_ => none

def copies (params : List Variable) (actuals : List Actual) (ts : Tokens) : Option (Copies × Tokens) := do
  let .symbol "{" :: ts := ts | none
  let (writes,rest) ← branch params actuals ts.length ts
  guard (writes.map Prod.fst).Nodup
  return (writes,rest)

private def annotation := "/* Trusted ABI, exit occupancy and nounwind; no foreign semantics are proved. */"

structure Seen (V L : Type) where
  name : String
  params : List V
  locals : List L
  symbol : String
  args : List Actual
  status : String
  rest : Tokens

def seen (signature : Tokens → Option (String × List V × Tokens)) (decls : Tokens → List L × Tokens)
    (text : String) : Option (Seen V L) := do
  let .name "static" :: .name "inline" :: ts ← Lexer.functionTokens (text.replace annotation " ") | none
  let (name,formals,.symbol "{" :: ts) ← signature ts | none
  let (locals,ts) := decls ts
  let .name "bool" :: .name status :: .symbol "=" :: ts := ts | none
  let (symbol,args,.symbol ";" :: ts) ← Scalar.Parser.callHead ts | none
  guard (Lexer.identifier status)
  return ⟨name,formals,locals,symbol,args,status,ts⟩

def exits (params : List Variable) (args : List Actual) (status : String) (ts : Tokens) : Option (Copies × Copies) := do
  let .name "if" :: .symbol "(" :: .name test :: .symbol ")" :: ts := ts | none
  let (yes,.name "else" :: ts) ← copies params args ts | none
  let (no,[.name "return",.name flag,.symbol ";",.symbol "}"]) ← copies params args ts | none
  guard (test == status && flag == status)
  return (yes,no)

def readWith (signature : Tokens → Option (String × List V × Tokens))
    (operands : List V → List Actual → Option (List Variable × List Actual))
    (text : String) : Option (List V × Handler) := do
  let ⟨name,formals,locals,symbol,args,status,ts⟩ ← seen signature Scalar.Parser.localDecls text
  let (params,args) ← operands formals args
  let vars := params ++ locals
  guard (vars.all (·.ty == .u64))
  guard (status :: symbol :: vars.map Variable.name).Nodup
  guard ((args.filter (·.pointer)).map Actual.place).Nodup
  let actuals ← args.mapM (operand params locals)
  let (yes,no) ← exits params args status ts
  return (formals,⟨name,params,symbol,actuals,yes,no⟩)

def read (text : String) : Option Handler :=
  (readWith (Scalar.Parser.boolSignature .restricted) (fun ps xs => some (ps,xs)) text).map Prod.snd

def mode : Tokens → Option (Bool × Tokens)
  | .name "uint64_t" :: .symbol "*" :: ts => some (true,ts)
  | .name "uint64_t" :: ts => some (false,ts)
  | _ => none

private def modes (item : Tokens → Option (α × Tokens)) : Nat → Tokens → Option (List α)
  | 0,_ => none
  | n+1,ts => do
    let (ptr,tail) ← item ts
    match tail with
    | [.symbol ")",.symbol ";"] => return [ptr]
    | .symbol "," :: ts => return ptr :: (← modes item n ts)
    | _ => none

def prototypeWith (item : Tokens → Option (α × Tokens)) (text symbol : String) : Option (List α) := do
  let .name "extern" :: .name "bool" :: .name name :: .symbol "(" :: ts ← Lexer.tokenize text | none
  guard (symbol == name)
  if let [.name "void",.symbol ")",.symbol ";"] := ts then return []
  modes item ts.length ts

def prototype := prototypeWith mode

end Parser

def declarationWith (item : Tokens → Option (α × Tokens)) (texts : List String) (symbol : String) : Option (List α) :=
  texts.findSome? fun text => (text.splitOn "\n").findSome? fun line =>
    if line.startsWith "extern bool " then Parser.prototypeWith item line symbol else none

def declaration := declarationWith Parser.mode

def resolve (texts : List String) (symbol : String) : Option Handler :=
  texts.findSome? fun text => (Parser.read text).filter (·.name == symbol)

end Vive.C.Scalar.Foreign
