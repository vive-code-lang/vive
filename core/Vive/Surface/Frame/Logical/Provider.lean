-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

def cInput : Parse String := do
  let head ← Surface.take
  if head.text == "_" && (← Surface.peek).text != "*" then return "arg"
  if head.text == "const" then return ← pointer "cptr<" (← Surface.take)
  if head.text == "len" then
    if ← Surface.accept ":" then return ← pointer "lenptr<" (← Surface.take)
  pointer "ptr<" head
where
  pointer (kind : String) (base : Token) : Parse String := do
    unless Core.Foreign.isCBase base.text do Surface.syntaxError base "expected a C pointer base type"
    Surface.expect "*"
    return kind ++ base.text ++ ">"

/-- An optional argument list precedes the C result mode. The physical
    header carries both in one word after the other provider clauses. -/
def cABI : Parse (List String) := do
  let start ← Surface.peek
  if ["via","effect","nowait","<eof>"].contains start.text then return []
  let args ← if start.text == "(" then Parser.parens cInput else pure #[]
  let mode ← Surface.take
  unless (Core.Foreign.CResult.ofName? mode.text).isSome do
    Surface.syntaxError mode "expected value, zero, nonnull, nullable, nonnegative or void"
  let hints := if args.isEmpty then "" else "<" ++ String.intercalate "," args.toList ++ ">"
  return ["abi",mode.text ++ hints]

def callback : Parse (List String) := do
  if ← Surface.accept "via" then return ["via",← parseWord ["effect","nowait","<eof>"]]
  return []

def effect : Parse (List String) := do
  let mark ← Surface.peek
  if ["effect","nowait"].contains mark.text then
    discard Surface.take
    return [mark.text,← parseWord ["<eof>"]]
  Surface.expect "<eof>"
  return []

def providerSuffix : Parse (List String) := do
  let abi ← cABI
  return (← callback) ++ (← effect) ++ abi

def providerMode (tokens : Array Token) : Nat × List String :=
  let mode := if tokens[3]?.any (fun t => Identifier.valid t.text) then tokens[2]!.text else ""
  match mode with
  | "noescape" => (3,["nounwind",mode])
  | "threadsafe" =>
    if tokens[3]!.text == "noescape" && tokens[4]?.any (fun t => Identifier.valid t.text) then
      (4,[mode,"nounwind","noescape"])
    else (3,[mode,"nounwind"])
  | "transfer" => (3,[mode,"nounwind"])
  | _ => (2,["nounwind"])

def cBinding? (tokens : Array Token) : Option (Nat × Token) := do
  let i ← tokens.findIdx? (·.text == "=")
  let name ← tokens[i+1]?
  if Identifier.valid name.text then return (i,name)
  none

def readProvider (path : String) (tokens : Array Token) (exported : Bool) : Except String (Array Token × Provider) := do
  let site := tokens[0]!
  unless tokens[1]?.any (·.text == "c") do failAt path site.toSite "S_SIGNATURE" "expected extern c or extern region"
  let some (binding,name) := cBinding? tokens |
    failAt path site.toSite "S_SIGNATURE" "expected = followed by a C symbol"
  let (suffix,_) ← Pass.finish providerSuffix {path,tokens,pos := binding+2}
  let (start,contract) := providerMode tokens
  return (#[site.toSite.token "fn"] ++ tokens.extract start binding ++ #[tokens.back!],
          {exported,contract,target := "c" :: name.text :: suffix})

/-- The two field names stay in the physical header when it is printed. -/
def readRegion (path : String) (tokens : Array Token) (exported : Bool) : Except String (Array Token × Provider) := do
  let site := tokens[0]!
  let expected := "expected = followed by the address and extent field names"
  let some (binding,address) := cBinding? tokens | failAt path site.toSite "S_SIGNATURE" expected
  let some extent := tokens[binding+2]? | failAt path site.toSite "S_SIGNATURE" expected
  unless Identifier.valid extent.text && binding+4 == tokens.size do
    failAt path extent.toSite "S_SIGNATURE" expected
  return (#[site.toSite.token "fn"] ++ tokens.extract 2 binding ++ #[tokens.back!],
          {exported, contract := ["nounwind","noescape"], target := ["region",address.text,extent.text]})

structure Prepared where
  tokens : Array Token
  provider : Option Provider := none
  progress : Bool := false
  mode : Option WordArithmetic := none
  column : Nat := 0

def prepareHeader (path : String) (input : Array Token) : Except String Prepared := do
  let exported := input[0]?.any (·.text == "pub")
  let tokens := if exported then input.extract 1 input.size else input
  if tokens[0]?.any (·.text == "extern") then
    let read := if tokens[1]?.any (·.text == "region") then readRegion else readProvider
    let (ts,provider) ← read path tokens exported
    return {tokens := ts,provider := some provider}
  let progress := progressAt tokens (argumentStart tokens)
  let (ts,mode,column) ← arithmeticHeader path tokens
  return {tokens := ts,mode,column,progress}

end Vive.Surface.Frame.Logical
