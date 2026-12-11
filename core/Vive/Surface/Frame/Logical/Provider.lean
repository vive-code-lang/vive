-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.RecordSyntax
import Vive.Source.HeaderKinds
import Vive.Surface.Frame.Logical.Normalize
import Vive.Surface.Syntax.Lists
import Vive.Core.IR.CCall

/-! Normalize a native declaration to the same logical signature
    reader used by a local procedure, retaining its provider contract. -/
namespace Vive.Surface.Frame.Logical

structure Provider where
  exported : Bool
  contract : List String
  target : List String

def cPointer (head : Token) : Parse String := do
  let ro := head.text == "const"
  let base ← if ro then Surface.take else pure head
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
  if head.text == "_" && (← Surface.peek).text != "*" then return "arg"
  unless ← Surface.accept ":" do return ← cPointer head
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

def cABI (address : Bool) : Parse (List String) := do
  let start ← Surface.peek
  if !address && ["via","effect","nowait","<eof>"].contains start.text then return []
  let args ← if start.text == "(" then Parser.parens cInput else pure #[]
  let mode ← Surface.take
  unless mode.text == "end" || (Core.Foreign.CResult.ofName? mode.text).isSome do
    Surface.syntaxError mode "expected value, zero, nonzero, nonnull, nullable, nonnegative, end or void"
  let mut inputs := args.toList
  if address then inputs := (← functionHint mode.text) :: inputs
  if mode.text == "end" then
    Surface.expect "("
    let name ← Surface.take
    unless Identifier.valid name.text do Surface.syntaxError name "expected a byte view name"
    Surface.expect ")"
    inputs := name.text :: inputs
  let hints := if inputs.isEmpty then "" else "<" ++ String.intercalate "," inputs ++ ">"
  return ["abi",mode.text ++ hints]

def callback : Parse (List String) := do
  unless ← Surface.accept "via" do return []
  let target ← parseWord ["(","effect","nowait","<eof>"]
  let start ← Surface.peek
  if start.text != "(" then return ["via",target]
  let names ← Parser.parens do
    let input ← Surface.take
    unless Identifier.valid input.text do Surface.syntaxError input "expected a captured parameter name"
    return input.text
  if names.isEmpty then Surface.syntaxError start "expected a nonempty callback prefix"
  return ["via",target,"bind",String.intercalate "," names.toList]

def effect : Parse (List String) := do
  let mark ← Surface.peek
  if ["effect","nowait"].contains mark.text then
    discard Surface.take
    return [mark.text,← parseWord ["<eof>"]]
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

def providerTarget : Parse (List String) := do
  let address ← Surface.accept "*"
  let head ← Surface.take
  let arg ← Surface.peek
  let result ← Surface.peekAt 1
  let kind := if address then none else readKind? head.text arg.text result.text
  let target ← match kind with
    | some op => headerRead op
    | none => do
      unless Identifier.valid head.text do Surface.syntaxError head "expected a C symbol or function address"
      pure head.text
  let abi ← cABI address
  return ["c", target] ++ (← callback) ++ (← effect) ++ abi

def scopedMode (tokens : Array Token) (n : Nat) (words : List String) : Nat × List String :=
  let mark := (tokens[n]?.map (·.text)).getD ""
  if (mark == "ambient" || mark == "default_fp" || mark == "saved_fp") && tokens[n+1]?.any (fun t => Identifier.valid t.text) then
    (n+1, words ++ [mark]) else (n, words)

def providerMode (tokens : Array Token) : Nat × List String :=
  let mode := if tokens[3]?.any (fun t => Identifier.valid t.text) then tokens[2]!.text else ""
  match mode with
  | "noescape" => scopedMode tokens 3 ["nounwind",mode]
  | "threadsafe" =>
    if tokens[3]!.text == "noescape" && tokens[4]?.any (fun t => Identifier.valid t.text) then
      scopedMode tokens 4 [mode,"nounwind","noescape"]
    else (3,[mode,"nounwind"])
  | "transfer" => (3,[mode,"nounwind"])
  | _ => (2,["nounwind"])

def assignment? (tokens : Array Token) := (bodyMarker? tokens).filter fun i => tokens[i]!.text == "="

def cBinding? (tokens : Array Token) : Option (Nat × Token) := do
  let i ← assignment? tokens
  let name ← tokens[i+1]?
  if Identifier.valid name.text then return (i,name)
  none

def readProvider (path : String) (tokens : Array Token) (exported : Bool) : Except String (Array Token × Provider) := do
  let site := tokens[0]!
  unless tokens[1]?.any (·.text == "c") do failAt path site.toSite "S_SIGNATURE" "expected extern c or extern region"
  let some binding := assignment? tokens |
    failAt path site.toSite "S_SIGNATURE" "expected = followed by a C symbol or function address"
  let (target,_) ← Pass.finish providerTarget {path,tokens,pos := binding+1}
  let (start,contract) := providerMode tokens
  return (#[site.toSite.token "fn"] ++ tokens.extract start binding ++ #[tokens.back!],
          {exported,contract,target})

/-- Singletons have a fixed extent. Initialization has no owner fields. -/
def singleExtent (address : String) : String :=
  if address == "initialize" || address == "location" || address == "layout" then "-" else "1"

def adapterName (op : String) := if op == "initialize" then "construct" else op

def readRegion (path : String) (tokens : Array Token) (exported : Bool) : Except String (Array Token × Provider) := do
  let site := tokens[0]!
  let expected := "expected = followed by an address field, address and extent fields, initialize, location, layout, or initialize/edit via a worker"
  let some (binding,address) := cBinding? tokens | failAt path site.toSite "S_SIGNATURE" expected
  if address.text ∈ ["edit","initialize"] && binding+4 < tokens.size then
    let (route,_) ← Pass.finish callback {path,tokens,pos := binding+2}
    let ["via",worker] := route | failAt path site.toSite "S_SIGNATURE" expected
    return (#[site.toSite.token "fn"] ++ tokens.extract 2 binding ++ #[tokens.back!],
            {exported, contract := ["nounwind","noescape"], target := ["region",adapterName address.text,"-","via",worker]})
  let extent ← if binding+3 == tokens.size then pure (singleExtent address.text) else do
    let some field := tokens[binding+2]? | failAt path site.toSite "S_SIGNATURE" expected
    unless Identifier.valid field.text && binding+4 == tokens.size do
      failAt path field.toSite "S_SIGNATURE" expected
    pure field.text
  return (#[site.toSite.token "fn"] ++ tokens.extract 2 binding ++ #[tokens.back!],
          {exported, contract := ["nounwind","noescape"], target := ["region",address.text,extent]})

structure Prepared where
  peer? : Option String := none
  tokens : Array Token
  provider : Option Provider := none
  progress : Bool := false
  mode : Option ArithmeticMode := none
  column : Nat := 0

def implicitHeader (tokens : Array Token) (pos : Nat := 0) :=
  tokens[pos]?.any (·.text == "private") && tokens[pos+1]?.any (fun t => Source.Bodies.implicitName t.text)

/-- Use the authored modifier's site for the implicit marker. The
    caller's name, grouped arguments and expression keep their sites. -/
def explicitHeader (tokens : Array Token) :=
  if implicitHeader tokens then
    #[tokens[0]!,tokens[0]!.toSite.token "fn"] ++ tokens.extract 1 tokens.size
  else tokens

/-- A private callable can opt in to the same single-sibling scope as a
    private product. The filename here may contain a contiguous hyphen. -/
def siblingAt? (tokens : Array Token) (i : Nat) : Option (String × Nat) := do
  guard (tokens[i]?.any (·.text == "open") && tokens[i+1]?.any (·.text == "in"))
  let mut file := ""
  for k in [i+2:tokens.size] do
    let t := tokens[k]!
    if k > i+2 then
      let prev := tokens[k-1]!
      guard (prev.line == t.line && prev.column+prev.text.length == t.column)
    file := file ++ t.text
    if Source.peerFilename file then return (file,k+1)
  none

def readPeer (path : String) (tokens : Array Token) : Except String (Array Token × Option String) := do
  let i := argumentStart tokens
  let some (file,stop) := siblingAt? tokens i | return (tokens,none)
  unless tokens[0]!.text == "private" do
    failAt path tokens[i]!.toSite "S_SIGNATURE" "only a private procedure can name a sibling"
  return (removeMarker tokens i (stop-i),some file)

def prepareHeader (path : String) (input : Array Token) : Except String Prepared := do
  let exported := input[0]?.any (·.text == "pub")
  let tokens := if exported then input.extract 1 input.size else explicitHeader input
  if tokens[0]?.any (·.text == "extern") then
    let read := if tokens[1]?.any (·.text == "region") then readRegion else readProvider
    let (ts,provider) ← read path tokens exported
    return {tokens := ts,provider := some provider}
  let (tokens,peer?) ← readPeer path tokens
  let progress := progressAt tokens (argumentStart tokens)
  let (ts,mode,column) ← arithmeticHeader path tokens
  return {tokens := ts,mode,column,progress,peer?}

end Vive.Surface.Frame.Logical
