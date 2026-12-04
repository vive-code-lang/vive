-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Frames
import Vive.Surface.Frame.Logical.Provider

namespace Vive.Surface.Frame.Logical

abbrev Signatures := Std.HashMap String (Array Token)

def signatureTokens (path : String) (ts : Array Token) (defaults : PlaceTypes) : Except String (String × Array Token) := do
  let name := ts[1]?.getD ts.back!
  unless Surface.validName name.text do
    failAt path name.toSite "S_SIGNATURE" "expected a named procedure signature"
  let signature := ts.extract 2 (ts.size-1)
  if signature.any (·.text == "=") then failAt path name.toSite "S_SIGNATURE" "signature cannot have a body"
  let tokens := signaturePlaces (#[name.toSite.token "fn",name] ++ signature ++ #[ts.back!])
  discard <| Pass.finish (parseHeader none defaults) {path,tokens}
  return (name.text,tokens.extract 2 (tokens.size-1))

def signature (path : String) (line : Nat) (text : String) (defaults : PlaceTypes) : Except String (String × Array Token) := do
  signatureTokens path (← lexFrame path text line) defaults

def expandNamed (path : String) (table : Signatures) (tokens : Array Token) (i : Nat) : Except String (Array Token) := do
  unless tokens[i]?.any (·.text == ":") do return tokens
  let site := tokens[i+1]!
  let some sig := table[site.text]? | failAt path site.toSite "S_SIGNATURE" s!"unknown signature '{site.text}'"
  return tokens.extract 0 i ++ sig ++ tokens.extract (i+2) tokens.size

def qualify (tokens : Array Token) (index : Nat) (qualifier : String) : Array Token :=
  if !qualifier.isEmpty && index+1 < tokens.size then
    tokens.modify index (fun name => {name with text := qualifier ++ name.text})
  else tokens

def substitute (path : String) (tokens : Array Token) (signatures : Signatures) (qualifier : String) :
    Except String (Array Token) := do
  let index := nameIndex tokens
  return qualify (← expandNamed path signatures tokens (index+1)) index qualifier

def decorate (prepared : Prepared) (h : Header) : Header :=
  let header := h.declaration.header
  let i := header.words.idxOf "proc" + 2 + (if h.declaration.procedure.get!.cold then 1 else 0)
  let header := if prepared.progress then
    {header with content := .text (header.words.take i ++ ["deadlock_free"] ++ header.words.drop i)}
    else header
  {h with declaration := {h.declaration with header,wordArithmetic := prepared.mode,arithmeticColumn := prepared.column}}

def asForeign (provider : Provider) (h : Header) : Header :=
  let vis := if provider.exported then [] else ["private"]
  let words := vis ++ ["foreign","trusted"] ++ provider.contract ++
    ["proc",h.declaration.procedure.get!.name,"c",provider.symbol] ++ provider.callback ++ h.declaration.header.words.drop 2
  {h with declaration := {h.declaration with header := {h.declaration.header with content := .text words}}}

def completeHeader (path : String) (tokens : Array Token) (p : Prepared) (h : Header) : Except String Header := do
  let some provider := p.provider | return decorate p h
  if h.declaration.procedure.get!.cold || !h.expression.isEmpty then
    failAt path tokens[0]!.toSite "S_SIGNATURE" "foreign procedures take a signature and a C symbol"
  return asForeign provider h

def parseTokens (path : String) (file : Option String) (input : Array Token)
    (signatures : Signatures := {}) (defaults : PlaceTypes := {}) (qualifier := "") : Except String Header := do
  let prepared ← prepareHeader path input
  let tokens ← substitute path prepared.tokens signatures qualifier
  let h := (← Pass.finish (parseHeader file defaults) {path,tokens := signaturePlaces tokens}).1
  completeHeader path tokens prepared h

def header (path : String) (file : Option String) (line : Nat) (text : String)
    (signatures : Signatures := {}) (defaults : PlaceTypes := {}) (qualifier := "") : Except String Header := do
  parseTokens path file (← lexFrame path text line) signatures defaults qualifier

end Vive.Surface.Frame.Logical
