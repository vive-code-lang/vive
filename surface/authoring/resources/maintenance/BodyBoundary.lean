-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- E05-only inspector: use the actual Core source parser, no reimplemented lexer.
import Vive.Source.Module
import Vive.JsonOutput

open Vive.Source Vive.JsonOutput

private def require (condition : Bool) (message : String) : Except String Unit :=
  if condition then .ok () else .error message

private def headers (m : Module) := m.declarations.toList.map (·.header.words)
private def bodies (m : Module) := m.declarations.toList.filterMap fun d =>
  if d.procedure.any (·.name == "relay") then none
  else some (d.header.words, d.body.toList.map (·.words))
private def names (m : Module) := m.declarations.toList.filterMap fun d => d.procedure.map (·.name)

private def inspect (before proposed body : String) : Except String Value := do
  let old ← parse before
  let next ← parse proposed
  require (names old == ["settle", "relay", "idle", "run"]) "unexpected frozen procedure inventory"
  require (old.declarations.size == 5) "unexpected frozen declaration count"
  let some selected := old.declarations.toList.find? (fun d => d.procedure.any (·.name == "relay"))
    | throw "missing private relay"
  require selected.isPrivate "relay must be private"
  let header := String.intercalate " " selected.header.words
  let separator := if body.endsWith "\n" then "" else "\n"
  let only ← parse (header ++ "\n" ++ body ++ separator ++ "end\n")
  require (only.declarations.size == 1 && names only == ["relay"])
    "response escapes the one-procedure body"
  require (headers only == [selected.header.words]) "response changed its fixed header"
  require (headers next == headers old && names next == names old)
    "top-level declarations or headers changed"
  require (bodies next == bodies old) "nonselected body changed"
  let some changed := next.declarations.toList.find? (fun d => d.procedure.any (·.name == "relay"))
    | throw "proposed relay missing"
  require (changed.body.toList.map (·.words) == only.declarations[0]!.body.toList.map (·.words))
    "proposed body differs from isolated response"
  return .object [
    ("schema", encode "E05-Core-body-boundary/1"), ("target", encode "relay"),
    ("declarations", encode next.declarations.size), ("procedures", encode (names next)),
    ("headers", encode (headers next)), ("isolated_body", encode true),
    ("nonselected_bodies_unchanged", encode true)]

def main (args : List String) : IO UInt32 := do
  let [before, proposed, body] := args
    | do IO.eprintln "E_INSPECTOR_ARGUMENT: expected BEFORE PROPOSED BODY"; return (64 : UInt32)
  try
    let before ← IO.FS.readFile before
    let proposed ← IO.FS.readFile proposed
    let body ← IO.FS.readFile body
    match inspect before proposed body with
    | .ok value => do
      IO.println value.compress
      return (0 : UInt32)
    | .error message => do
      IO.eprintln ("E_BODY_SCOPE: " ++ message)
      return (2 : UInt32)
  catch error =>
    IO.eprintln ("E_INSPECTOR_IO: " ++ toString error)
    return (70 : UInt32)
