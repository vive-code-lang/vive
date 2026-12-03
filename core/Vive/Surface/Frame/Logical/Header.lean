-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Frames
import Vive.Surface.Frame.Logical.Normalize

namespace Vive.Surface.Frame.Logical

abbrev Signatures := Std.HashMap String (Array Token)

def signature (path : String) (line : Nat) (text : String) (defaults : PlaceTypes) : Except String (String × Array Token) := do
  let ts ← lexFrame path text line
  let name := ts[1]?.getD ts.back!
  unless Surface.validName name.text do
    failAt path name.toSite "S_SIGNATURE" "expected a named procedure signature"
  let signature := ts.extract 2 (ts.size-1)
  if signature.any (·.text == "=") then failAt path name.toSite "S_SIGNATURE" "signature cannot have a body"
  let tokens := signaturePlaces (#[name.toSite.token "fn",name] ++ signature ++ #[ts.back!])
  discard <| Pass.finish (parseHeader none defaults) {path,tokens}
  return (name.text,tokens.extract 2 (tokens.size-1))

def parseTokens (path : String) (file : Option String) (input : Array Token)
    (signatures : Signatures := {}) (defaults : PlaceTypes := {}) (qualifier := "") : Except String Header := do
  let mut tokens := input
  let mut provider := none
  let exported := tokens[0]!.text == "pub"
  if exported then tokens := tokens.extract 1 tokens.size
  let visibility := if exported then [] else ["private"]
  if tokens[0]!.text == "extern" then
    let site := tokens[0]!
    unless tokens[1]!.text == "c" do failAt path site.toSite "S_SIGNATURE" "expected extern c"
    let some binding := tokens.findIdx? (·.text == "=") |
      failAt path site.toSite "S_SIGNATURE" "expected = followed by a C symbol"
    unless Identifier.valid tokens[binding+1]!.text do
      failAt path site.toSite "S_SIGNATURE" "expected = followed by a C symbol"
    let suffix : Parse (List String) := do
      let callback ← if ← Surface.accept "via" then
          pure ["via",← parseWord ["effect","nowait","<eof>"]] else pure []
      let mark ← Surface.peek
      if ["effect","nowait"].contains mark.text then
        discard Surface.take
        return callback ++ [mark.text,← parseWord ["<eof>"]]
      Surface.expect "<eof>"
      return callback
    let (callback,_) ← Pass.finish suffix {path,tokens,pos := binding+2}
    let mode := if Identifier.valid tokens[3]!.text then tokens[2]!.text else ""
    let (start, contract) := match mode with
      | "noescape" => (3, ["nounwind", mode])
      | "threadsafe" =>
        if tokens[3]!.text == "noescape" && Identifier.valid tokens[4]!.text then
          (4, [mode, "nounwind", "noescape"])
        else (3, [mode, "nounwind"])
      | "transfer" => (3, [mode, "nounwind"])
      | _ => (2, ["nounwind"])
    provider := some (contract, tokens[binding+1]!.text, callback)
    tokens := #[site.toSite.token "fn"] ++
      tokens.extract start binding ++ #[tokens.back!]
  let start := argumentStart tokens
  let deadlockFree := provider.isNone && tokens[start]?.any (·.text == "[") &&
    tokens[start+1]?.any (·.text == "deadlock_free")
  let (raw,mode,column) ← if provider.isNone then arithmeticHeader path tokens else pure (tokens,none,0)
  tokens := raw
  let i := if ["private","policy"].contains tokens[0]!.text then 3 else 2
  if tokens[i]?.any (·.text == ":") then
    let site := tokens[i+1]!
    let some sig := signatures[site.text]? | failAt path site.toSite "S_SIGNATURE" s!"unknown signature '{site.text}'"
    tokens := tokens.extract 0 i ++ sig ++ tokens.extract (i+2) tokens.size
  if !qualifier.isEmpty && i < tokens.size then
    let name := tokens[i-1]!
    tokens := tokens.set! (i-1) {name with text := qualifier ++ name.text}
  let h := (← Pass.finish (parseHeader file defaults) {path,tokens := signaturePlaces tokens}).1
  let some (contract, externalName, callback) := provider |
    let header := h.declaration.header
    let i := header.words.idxOf "proc" + 2 + (if h.declaration.procedure.get!.cold then 1 else 0)
    let header := if deadlockFree then
      {header with content := .text (header.words.take i ++ ["deadlock_free"] ++ header.words.drop i)}
      else header
    return {h with declaration := {h.declaration with header, wordArithmetic := mode, arithmeticColumn := column}}
  let proc := h.declaration.procedure.get!
  if proc.cold || !h.expression.isEmpty then
    failAt path tokens[0]!.toSite "S_SIGNATURE" "foreign procedures take a signature and a C symbol"
  let words := visibility ++ ["foreign","trusted"] ++ contract ++ ["proc",proc.name,"c",externalName] ++ callback ++
    h.declaration.header.words.drop 2
  return {h with declaration := {h.declaration with header := {h.declaration.header with content := .text words}}}

def header (path : String) (file : Option String) (line : Nat) (text : String)
    (signatures : Signatures := {}) (defaults : PlaceTypes := {}) (qualifier := "") : Except String Header := do
  parseTokens path file (← lexFrame path text line) signatures defaults qualifier

end Vive.Surface.Frame.Logical
