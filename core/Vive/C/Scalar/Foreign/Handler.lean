-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Associations
import Vive.C.Scalar.Worker.Calls
import Vive.C.Reader
import Vive.Analysis.Indexed.Tables
import Vive.Core.DeferredIndex
import Vive.Identifier.Distinct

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
  savesControls : Bool
  deriving Repr

def Handler.writes (h : Handler) (ok : Bool) : Copies := if ok then h.success else h.refusal

namespace Parser

attribute [local instance] decideDistinct

def operand (params locals : Std.HashMap Place Nat) (arg : Actual) : Option (Option Nat) := do
  if arg.pointer then
    guard (locals.contains arg.place)
    return none
  return some (← params[arg.place]?)

abbrev Pointers := Std.HashMap (Bool × Place) Nat

def locations (params : List Variable) (host : List Actual) : Thunk (Pointers × Pointers) := Core.deferredIndex fun _ =>
  (Analysis.Indexed.firstPositions params fun v => (v.pointer,v.place),
   Analysis.Indexed.firstPositions host fun a => (a.pointer,a.place))

def copy (loc : Thunk (Pointers × Pointers)) (ts : Tokens) : Option ((Nat × Nat) × Tokens) := do
  let (.outer dest,.symbol "=" :: rest) ← Scalar.Parser.object {} ts | none
  let (.outer src,.symbol ";" :: tail) ← Scalar.Parser.object {} rest | none
  let i ← loc.get.1[(true,dest)]?
  let j ← loc.get.2[(true,src)]?
  return ((i,j),tail)

def copies (loc : Thunk (Pointers × Pointers)) (ts : Tokens) : Option Copies := do
  let (writes,tail) := TokenReader.many (copy loc) ts
  guard (tail = [] ∧ (writes.map Prod.fst).Nodup)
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
  saved : Option String

def seen (signature : Tokens → Option (String × List V × Tokens)) (decls : Tokens → List L × Tokens)
    (ts : Tokens) (mixed := false) : Option (Seen V L) := do
  let .name "static" :: .name "inline" :: ts := ts | none
  let (name,formals,.symbol "{" :: ts) ← signature ts | none
  let (locals,ts) := decls ts
  let control := Read.after "vv_ieee_control" Read.named <* Read.skip "= vv_ieee_save();"
  let (saved,ts) ← if mixed then optional control ts else some (none,ts)
  let .name "bool" :: .name status :: .symbol "=" :: ts := ts | none
  let (symbol,args,.symbol ";" :: ts) ← Scalar.Parser.callHead ts | none
  guard (Lexer.identifier status && saved.all Lexer.identifier)
  let (_,rest) ← saved.elim (pure ()) (fun id =>
    Read.equal (Read.after "vv_ieee_restore(" Read.named) id <* Read.skip ");") ts
  return ⟨name,formals,locals,symbol,args,status,rest,saved⟩

@[inline] private def returning (end_ : String) : Read Tokens := fun ts => do
  let (body,rest) := ts.span (· != .name "return")
  return (body,← Header.consume end_ rest)

open Read in
/-- Split the two write lists only after checking which status reaches each return. -/
def exitBodies (status : String) : Tokens → Option (Tokens × Tokens) := complete do
  if ← accept "return" then
    equal named status
    skip "; }"
    return ([],[])
  equal (after "if (!" named) status
  skip ")"
  let no ← if ← accept "return false;" then pure [] else after "{" (returning "return false; }")
  return (← returning "return true; }",no)

def exits (params : List Variable) (args : List Actual) (status : String) (ts : Tokens) : Option (Copies × Copies) := do
  let (yes,no) ← exitBodies status ts
  let loc := locations params args
  return (← copies loc yes, ← copies loc no)

def readWith (signature : Tokens → Option (String × List V × Tokens))
    (operands : List V → List Actual → Option (List Variable × List Actual))
    (ts : Tokens) (mixed := false) : Option (List V × Handler) := do
  let ⟨name,formals,locals,symbol,args,status,ts,saved⟩ ← seen signature Scalar.Parser.localDecls ts mixed
  let (params,args) ← operands formals args
  let vars := params ++ locals
  guard (vars.all (·.ty == .u64))
  let names := status :: symbol :: vars.map Variable.name
  let unique := saved.elim names fun id => id :: "vv_ieee_save" :: "vv_ieee_restore" :: "vv_ieee_control" :: names
  guard unique.Nodup
  guard ((args.filter (·.pointer)).map Actual.place).Nodup
  let inputs := Analysis.Indexed.firstPositions params Variable.place
  let staged := Analysis.Indexed.firstPositions locals Variable.place
  let actuals ← args.mapM (operand inputs staged)
  let (yes,no) ← exits params args status ts
  return (formals,⟨name,params,symbol,actuals,yes,no,saved.isSome⟩)

def fromTokens (ts : Tokens) (mixed := false) : Option Handler :=
  (readWith (Scalar.Parser.boolSignature .restricted) (fun ps xs => some (ps,xs)) ts mixed).map Prod.snd

def reader (mixed : Bool) (text : String) : Option Handler :=
  (tokens text).bind (fromTokens · mixed)

abbrev read := reader false

def mode : Tokens → Option (Bool × Tokens)
  | .name "uint64_t" :: .symbol "*" :: ts => some (true,ts)
  | .name "uint64_t" :: ts => some (false,ts)
  | _ => none

end Parser

def declarationWith (item : TokenReader α) (texts : List String) (symbol : String) : Option (List α) :=
  Scalar.Parser.findPrototype texts [.name symbol] (TokenReader.formals item)

def declaration := declarationWith Parser.mode

abbrev Prototypes (α : Type) := Analysis.Associations String (List α)

/-- Keep the first complete prototype for each symbol in the supplied C unit. -/
def declarationsWith (item : TokenReader α) (texts : List String) : Prototypes α :=
  .ofList (texts.flatMap fun text => (Scalar.Parser.prototypes Read.named (TokenReader.formals item) text).toList)

abbrev declarations := declarationsWith Parser.mode

def resolveIn (mixed : Bool) (texts : List String) (symbol : String) : Option Handler :=
  texts.findSome? fun text => (Parser.reader mixed text).filter (·.name == symbol)

abbrev resolve := resolveIn false

end Vive.C.Scalar.Foreign
