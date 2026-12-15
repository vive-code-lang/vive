-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Parser.Expressions

namespace Vive.C.Mapped.Body
namespace Parser
def expanded := "#if defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__) && defined(__GNUC__) && !defined(__clang__)"

/-- Keep both transfers and the exact directive rows. Tokens from
    either branch contribute to the worker's helper references. -/
def targetTokens (text : String) : Option Scalar.Tokens := do
  if let some ts := Scalar.Lexer.functionTokens text then return ts
  guard (Source.Rows.any text (· == expanded.toSubstring))
  let body ← Scalar.Lexer.functionSource text
  let rows ← (body.splitOn "\n").mapM fun line =>
    if line == expanded || line == "#else" || line == "#endif" then some [.symbol line]
    else Scalar.Lexer.tokenize line
  return rows.flatten

theorem ordinaryTokens (h : Scalar.Lexer.functionTokens text = some ts) : targetTokens text = some ts := by
  simp [targetTokens,h]

private def whole (vs : Vars) (f : Scalar.Fragment) : Option (Nat × Nat × List Nat) := do
  guard f.declarations.isEmpty
  let [.assign (.outer p) (.load (.outer q))] := f.body | none
  let (dst,outer) ← memberPath vs p
  let src ← vs.id? q
  guard (dst != src && !outer.isEmpty && outer.all (· == 0))
  return (dst,src,outer)

def expandedMove (vs : Vars) (ts : Scalar.Tokens) : Option (Block × Scalar.Tokens) := do
  let (fast,.symbol "#else" :: tail) ← Scalar.Parser.fragment ts | none
  let (slow,.symbol "#endif" :: rest) ← Scalar.Parser.fragment tail | none
  guard (fast.declarations.isEmpty && fast.next == slow.next)
  let (destination,source,outer) ← whole vs slow
  let paths ← fast.body.mapM fun op => do
    let .assign (.outer p) (.load (.outer q)) := op | none
    let (dst,to_) ← memberPath vs p
    let (src,from_) ← memberPath vs q
    guard (src == source && dst == destination && to_ == outer ++ from_)
    return from_
  return (.assign destination (.wrap source outer.length paths) slow.next,rest)
end Parser
end Vive.C.Mapped.Body
