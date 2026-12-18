-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.HeaderKinds
import Vive.Surface.Frame.Logical.Parameters
import Vive.Core.IR.CCall

/-! Normalize a native declaration to the same logical signature
    reader used by a local procedure, retaining its provider contract. -/
namespace Vive.Surface.Frame.Logical

structure Provider where
  contract : List String
  target : List String
  callbackTokens : Array Token

def cPointer (head : Token) : Parse String := do
  let ro := head.text == "const"
  let base ← if ro then Surface.requireLexical head *> Surface.take else pure head
  unless Core.Foreign.isCBase base.text do Surface.syntaxError base "expected a C pointer base type"
  Surface.expect "*"
  return (if ro then "cptr<" else "ptr<") ++ base.text ++ ">"

/-- A writable cell holds a scalar or a pointer to a possibly const object. -/
def cCell : Parse String := do
  let head ← Surface.take
  let ptr ← cPointer head
  if ← Surface.accept "*" then return ptr
  if head.text == "const" then Surface.syntaxError head "expected a writable C cell"
  return head.text

def cInput : Parse String := do
  let head ← Surface.take
  if head.text == "_" && (← Surface.peek).text != "*" then
    Surface.requireLexical head
    return "arg"
  unless ← Surface.accept ":" do return ← cPointer head
  Surface.requireLexical head
  if head.text == "out" || head.text == "inout" then
    let ty ← cCell
    if ← Surface.accept "." then
      let field ← Surface.take
      unless head.text == "out" && Core.Foreign.isCSymbol ty && Core.Foreign.isCSymbol field.text do
        Surface.syntaxError field "expected out:Type*.member"
      return "outmember<" ++ ty ++ "," ++ field.text ++ ">"
    return head.text ++ "ptr<" ++ ty ++ ">"
  if head.text == "fn" then
    let name ← Surface.take
    unless Core.Foreign.isCSymbol name.text do Surface.syntaxError name "expected a C function pointer typedef"
    return "fnptr<" ++ name.text ++ ">"
  if head.text == "len" then
    let base ← Surface.take
    unless Core.Foreign.isCBase base.text do Surface.syntaxError base "expected a C scalar type"
    Surface.expect "*"
    return "lenptr<" ++ base.text ++ ">"
  if head.text == "data" then return "data<" ++ (← cPointer (← Surface.take)) ++ ">"
  Surface.syntaxError head "expected fn:, data:, len:, out: or inout: in a C argument hint"

/-- The first input of an addressed call specifies the native return type. -/
def functionHint (mode : String) : Parse String := do
  if mode == "nullable" || mode == "nonnull" then
    Surface.expect "("
    let ptr ← cPointer (← Surface.take)
    Surface.expect ")"
    return "fn<" ++ ptr ++ ">"
  if mode == "value" then
    unless ← Surface.accept "(" do return "fn"
    let base ← Surface.take
    unless Core.Foreign.isCBase base.text do Surface.syntaxError base "expected a C scalar type"
    Surface.expect ")"
    return "fn<" ++ base.text ++ ">"
  return "fn"

/-- The addressed input, end view and callback prefix all use the
    labels visible in the procedure's declared input groups. -/
def inputLabel : Parse String := do return ".".intercalate (← memberPath)

def cABI (address : Bool) : Parse (List String) := do
  let start ← Surface.peek
  if !address && ["via","effect","nowait","<eof>"].contains start.text then return []
  let args ← if start.text == "(" then Parser.parens cInput else pure #[]
  let mode ← Surface.take
  Surface.requireLexical mode
  unless mode.text == "end" || (Core.Foreign.CResult.ofName? mode.text).isSome do
    Surface.syntaxError mode "expected value, zero, nonzero, nonnull, nullable, nonnegative, end or void"
  let mut inputs := args.toList
  if address then inputs := (← functionHint mode.text) :: inputs
  if mode.text == "end" then
    Surface.expect "("
    let name ← inputLabel
    Surface.expect ")"
    inputs := name :: inputs
  let hints := if inputs.isEmpty then "" else "<" ++ String.intercalate "," inputs ++ ">"
  return ["abi",mode.text ++ hints]

def callback : Parse (List String × Array Token) := do
  unless ← Surface.acceptKeyword "via" do return ([],#[])
  let first ← get
  let target ← namedWord ["(","effect","nowait","<eof>"]
  let start ← Surface.peek
  let tokens := first.tokens.extract first.pos (← get).pos
  if start.text != "(" then return (["via",target],tokens)
  let names ← Parser.parens inputLabel
  if names.isEmpty then Surface.syntaxError start "expected a nonempty callback prefix"
  return (["via",target,"bind",String.intercalate "," names.toList],tokens)

def effect : Parse (List String) := do
  let mark ← Surface.peek
  if ["effect","nowait"].contains mark.text then
    Surface.takeKeyword
    return [mark.text,← namedWord ["<eof>"]]
  Surface.expect "<eof>"
  return []

/-- An existing call named address or defined can still use any normal return
    convention, hints or callback. A header query has a name and a result. -/
def readKind? (head arg result : String) : Option Core.Foreign.HeaderRead :=
  match head with
  | "." => some .member
  | "const" => some .constant
  | "sizeof" => some .size
  | "alignof" => some .alignment
  | "address" | "defined" =>
    if arg != "via" && Identifier.valid arg && (Core.Foreign.CResult.ofName? result).isSome then
      some (if head == "address" then .address else .defined)
    else none
  | _ => none

def headerRead (kind : Core.Foreign.HeaderRead) : Parse String := do
  if kind = .size ∨ kind = .alignment then Surface.expect "("
  let name ← Surface.take
  unless Identifier.valid name.text do Surface.syntaxError name "expected a single C name"
  if kind = .size ∨ kind = .alignment then Surface.expect ")"
  return kind.mark ++ name.text

def providerTarget : Parse (List String × Array Token) := do
  let address ← Surface.accept "*"
  let target ← if address then inputLabel else do
    let head ← Surface.take
    let arg ← Surface.peek
    let result ← Surface.peekAt 1
    match readKind? head.text arg.text result.text with
    | some op => Surface.requireLexical head *> headerRead op
    | none =>
      unless Identifier.valid head.text do Surface.syntaxError head "expected a C symbol or function address"
      pure head.text
  let abi ← cABI address
  let via ← callback
  return ([target] ++ via.1 ++ (← effect) ++ abi,via.2)

/-- Singletons have a fixed extent. Initialization has no owner fields. -/
def singleExtent (address : Token) : String :=
  if address.lexical && ["initialize","location","layout"].contains address.text then "-" else "1"

def adapterName (op : String) := if op == "initialize" then "construct" else op

def regionTarget : Parse (List String × Array Token) := do
  let address ← Surface.take
  let field := address.unquoted.text
  unless Identifier.valid field do
    Surface.syntaxError address "expected an address field, initialize, edit, location or layout"
  if address.text ∈ ["edit","initialize"] && (← Surface.peek).text == "via" then
    Surface.requireLexical address
    let (["via",worker],tokens) ← callback | Surface.syntaxError address "expected via WORKER"
    Surface.expect "<eof>"
    return ([adapterName address.text,"-","via",worker],tokens)
  if ← Surface.accept "<eof>" then return ([field,singleExtent address],#[])
  let extent := (← Surface.take).unquoted
  unless Identifier.valid extent.text do Surface.syntaxError extent "expected an extent field"
  Surface.expect "<eof>"
  return ([field,extent.text],#[])

def providerHead? (ts : Array Token) := ts.findIdx? (fun t => t.text == "fn" || t.text == "proc")

/-- Only the final assignment binds a provider. Earlier assignments
    are defaults in the ordinary header. -/
def assignment? (ts : Array Token) : Option Nat := last ts.size
where
  last : Nat → Option Nat
    | 0 => none
    | i+1 => if ts[i]!.text == "=" then some i else last i

/-- The callable introducer delimits the provider mode. All names and defaults after it
    belong to the ordinary callable header. -/
def readProvider (path : String) (tokens : Array Token) : Except String (Array Token × Provider) := do
  let site := tokens[0]!.toSite
  let kind := tokens[1]!.text
  unless ["c","region"].contains kind do failAt path site "S_SIGNATURE" "expected extern c or extern region"
  let some start := providerHead? tokens | failAt path site "S_SIGNATURE" "expected fn or proc after the provider mode"
  let contract := (tokens.extract 1 start).toList.map (·.text)
  let ts := tokens.extract start tokens.size
  let some binding := assignment? ts |
    failAt path site "S_SIGNATURE" "expected = followed by a provider target"
  let read := if kind == "region" then regionTarget else providerTarget
  let (target,_) ← Pass.finish read {path,tokens := ts,pos := binding+1}
  return (#[site.token ts[0]!.text] ++ ts.extract 1 binding ++ #[ts.back!], {contract,target := target.1,callbackTokens := target.2})

structure Prepared where
  peer? : Option String := none
  tokens : Array Token
  provider : Option Provider := none
  progress : Bool := false
  mode : Option ArithmeticMode := none
  column : Nat := 0

def readPeer (path : String) (tokens : Array Token) (exported : Bool) : Except String (Array Token × Option String) := do
  let i := argumentStart tokens
  let some (file,stop) := siblingAt? tokens i | return (tokens,none)
  if exported then
    failAt path tokens[i]!.toSite "S_SIGNATURE" "only a private procedure can name a sibling"
  return (removeMarker tokens i (stop-i),some file)

def prepareHeader (path : String) (input : Array Token) : Except String Prepared := do
  let exported := input[0]?.any (·.text == "pub")
  let tokens := if exported then input.extract 1 input.size else input
  if tokens[0]?.any (·.text == "extern") then
    let (ts,provider) ← readProvider path tokens
    return {tokens := ts,provider := some provider}
  let (tokens,peer?) ← readPeer path tokens exported
  let i := argumentStart tokens
  let progress := progressAt tokens i
  let (ts,mode,column) ← arithmeticAt path (if progress then removeMarker tokens i else tokens) i
  return {tokens := ts,mode,column,progress,peer?}

end Vive.Surface.Frame.Logical
