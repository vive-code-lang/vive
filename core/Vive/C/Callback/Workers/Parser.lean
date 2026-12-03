-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Workers.Code

/-! Reparse complete C definitions. Local declarations allocate independent objects, and pointer uses resolve to their referents. A drop call is a no-op only when the supplied unit contains its matching empty function. The fault guard binds the same local status as the subsequent boolean branch. -/
namespace Vive.C.Callback.Workers

open Scalar (Tokens)
namespace Parser
open Callback.Parser (Read name expect)

private def locals : Tokens → List Formal × Tokens
  | .name ty :: .name id :: .symbol ";" :: tail =>
    if Scalar.Lexer.identifier id && ty != "goto" then
      let (vs,rest) := locals tail
      (⟨⟨ty,false,false⟩,id⟩::vs,rest)
    else ([],.name ty :: .name id :: .symbol ";" :: tail)
  | ts => ([],ts)

private def declarations (faults : Bool) : Scalar.Parser.Declarations Formal where
  signature := fun ts => do
    let ts ← Scalar.Header.consume (if faults then "int" else "bool") ts
    Scalar.Parser.functionHeadWith (Callback.Parser.formal true) ts
  locals
  name := Formal.name

private def ret (faults : Bool) : Tokens → Option (Block × Tokens)
  | .name "return" :: .name "true" :: .symbol ";" :: ts => some (.ret .success,ts)
  | .name "return" :: .name "false" :: .symbol ";" :: ts => some (.ret .failure,ts)
  | .name "return" :: .symbol "-" :: .number 1 :: .symbol ";" :: ts =>
    if faults then some (.ret .fault,ts) else none
  | _ => none

private def drop? (l : Layout) (vars : Frame) (ts : Tokens) : Option Tokens := do
  let (sym,[arg],.symbol ";" :: rest) ← Scalar.Parser.callHead ts | none
  let ⟨⟨.record alias _,true⟩,_⟩ ← actual vars arg | none
  guard (l.drops.lookup sym == some alias)
  return rest

private def faultTest (id : String) : Read (String × String × String) := do
  expect ("if (" ++ id ++ " < 0)")
  let fault ← Scalar.Parser.jump
  expect ("if (" ++ id ++ ")")
  let yes ← Scalar.Parser.jump
  let no ← Scalar.Parser.jump
  expect "}"
  return (yes,no,fault)

private def exceptional (vars : Frame) (vs : List Formal) (ts : Tokens) : Option (Block × Tokens) := do
  let .symbol "{" :: .name "int" :: .name id :: .symbol "=" :: ts := ts | none
  let (target,slots,.symbol ";" :: tail) ← Scalar.Parser.callHead ts | none
  guard (Scalar.Lexer.identifier id && target != id && !(vs.map Formal.name).contains id)
  let ((yes,no,fault),rest) ← faultTest id tail
  return (←call vars ⟨target,slots,yes,no⟩ (some fault),rest)

private def block (l : Layout) (faults : Bool) (vs : List Formal) (ts : Tokens) : Option (Block × Tokens) := do
  let vars ← allocate l 0 vs
  let ts := (drop? l vars ts).getD ts
  if let some out := ret faults ts then return out
  if let some out := exceptional vars vs ts then return out
  if let some (s,rest) := Scalar.Parser.invocation ts then return (← call vars s none,rest)
  let (f,rest) ← Scalar.Parser.fragment ts
  return (←fragment vars f,rest)

def parse (l : Layout) (text : String) : Option Code := do
  let ts ← Scalar.Lexer.functionTokens text
  let .name "static" :: .name "inline" :: .name retTy :: _ := ts | none
  let exceptional := retTy == "int"
  let w ← Scalar.Parser.parseWorkerIn (declarations exceptional) (block l exceptional) text id (fun _ => some ts)
  return ⟨w,←modes l w.params,exceptional⟩

end Parser

abbrev Program := List Code

def program (u : TranslationUnit) := u.definitions.filterMap (Parser.parse (layout u.declarations))

def find (p : Program) (name : String) := p.find? (·.syntax_.name == name)
def budget (p : Program) := (p.map (·.syntax_.blocks.length)).sum

theorem definition {u : TranslationUnit} (h : find (program u) id_ = some w) :
    ∃ text ∈ u.definitions, Parser.parse (layout u.declarations) text = some w := by
  exact List.mem_filterMap.mp (List.mem_of_find?_eq_some h)

end Vive.C.Callback.Workers
