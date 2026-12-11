-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Worker.Calls
import Vive.Source.Rows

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

def branch (params : List Variable) (actuals : List Actual) : Nat → Tokens → Option Copies
  | _,[] => some []
  | n+1,ts => do
    let (head,tail) ← copy params actuals ts
    return head :: (← branch params actuals n tail)
  | _,_ => none

def copies (params : List Variable) (actuals : List Actual) (ts : Tokens) : Option Copies := do
  let writes ← branch params actuals ts.length ts
  guard (writes.map Prod.fst).Nodup
  return writes

def annotation := "/* Trusted ABI, exit occupancy and nounwind; no foreign semantics are proved. */"

def unannotated (text : String) := text.replace annotation " "

def tokens (text : String) := Lexer.functionTokens (unannotated text)

structure Seen (V L : Type) where
  name : String
  params : List V
  locals : List L
  symbol : String
  args : List Actual
  status : String
  rest : Tokens

def seen (signature : Tokens → Option (String × List V × Tokens)) (decls : Tokens → List L × Tokens)
    (ts : Tokens) : Option (Seen V L) := do
  let .name "static" :: .name "inline" :: ts := ts | none
  let (name,formals,.symbol "{" :: ts) ← signature ts | none
  let (locals,ts) := decls ts
  let .name "bool" :: .name status :: .symbol "=" :: ts := ts | none
  let (symbol,args,.symbol ";" :: ts) ← Scalar.Parser.callHead ts | none
  guard (Lexer.identifier status)
  return ⟨name,formals,locals,symbol,args,status,ts⟩

/-- Split the two write lists only after checking which status reaches each return. -/
def exitBodies (status : String) (ts : Tokens) : Option (Tokens × Tokens) := do
  if ts == [.name "return", .name status, .symbol ";", .symbol "}"] then return ([],[])
  let .name "if" :: .symbol "(" :: .symbol "!" :: .name test :: .symbol ")" :: ts := ts | none
  guard (test == status)
  let (no,rest) ← match ts with
    | .name "return" :: .name "false" :: .symbol ";" :: rest => some ([],rest)
    | .symbol "{" :: body => do
      let (no,.name "return" :: .name "false" :: .symbol ";" :: .symbol "}" :: rest) :=
        body.span (· != .name "return") | none
      pure (no,rest)
    | _ => none
  let (yes,[.name "return", .name "true", .symbol ";", .symbol "}"]) :=
    rest.span (· != .name "return") | none
  return (yes,no)

def exits (params : List Variable) (args : List Actual) (status : String) (ts : Tokens) : Option (Copies × Copies) := do
  let (yes,no) ← exitBodies status ts
  return (← copies params args yes, ← copies params args no)

def readWith (signature : Tokens → Option (String × List V × Tokens))
    (operands : List V → List Actual → Option (List Variable × List Actual))
    (ts : Tokens) : Option (List V × Handler) := do
  let ⟨name,formals,locals,symbol,args,status,ts⟩ ← seen signature Scalar.Parser.localDecls ts
  let (params,args) ← operands formals args
  let vars := params ++ locals
  guard (vars.all (·.ty == .u64))
  guard (status :: symbol :: vars.map Variable.name).Nodup
  guard ((args.filter (·.pointer)).map Actual.place).Nodup
  let actuals ← args.mapM (operand params locals)
  let (yes,no) ← exits params args status ts
  return (formals,⟨name,params,symbol,actuals,yes,no⟩)

def fromTokens (ts : Tokens) : Option Handler :=
  (readWith (Scalar.Parser.boolSignature .restricted) (fun ps xs => some (ps,xs)) ts).map Prod.snd

def read (text : String) : Option Handler :=
  (tokens text).bind fromTokens

def mode : Tokens → Option (Bool × Tokens)
  | .name "uint64_t" :: .symbol "*" :: ts => some (true,ts)
  | .name "uint64_t" :: ts => some (false,ts)
  | _ => none

def prototypeWith (item : TokenReader α) (text symbol : String) : Option (List α) := do
  let .name "extern" :: .name "bool" :: .name name :: .symbol "(" :: ts ← Lexer.tokenize text | none
  guard (symbol == name)
  if let [.name "void",.symbol ")",.symbol ";"] := ts then return []
  let (args,[.symbol ";"]) ← TokenReader.parameters item ts | none
  return args

def prototype := prototypeWith mode

end Parser

/-- Read the first well-formed declaration of this symbol. Stream the
    rows and check the name prefix before tokenizing a candidate.
    The prototype reader checks the complete name and parameter list. -/
def declarationWith (item : TokenReader α) (texts : List String) (symbol : String) : Option (List α) :=
  let name := symbol.toSubstring
  texts.findSome? fun text =>
    let candidates := Source.Rows.collectWith text (fun row => do
      let rest ← row.slice.dropPrefix? "extern bool ".toSubstring
      let _ ← (rest.dropWhile Lexer.spaces).dropPrefix? name
      return row.slice) {} #[]
    candidates.findSome? fun line => Parser.prototypeWith item line.toString symbol

def declaration := declarationWith Parser.mode

def resolve (texts : List String) (symbol : String) : Option Handler :=
  texts.findSome? fun text => (Parser.read text).filter (·.name == symbol)

end Vive.C.Scalar.Foreign
