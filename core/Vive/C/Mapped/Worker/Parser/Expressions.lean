-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Parser
import Vive.C.Mapped.Worker.Parser.Declarations

/-! Read the projections, descriptor initializers and indexing operators
used in application-record workers. Source and destination names are
resolved against the actual worker declarations. -/
namespace Vive.C.Mapped.Body.Parser
open Scalar (Tokens)
open Vive.Core.IR (Arg)

def operand (vars : Vars) : Scalar.Expr → Option Arg
  | .literal .u64 n => do
    guard (0 ≤ n && n < 2^64)
    return .lit n.toNat.toUInt64
  | .load (.outer p) => do return .reg (← vars.id? p)
  | _ => none

private def length (vars : Vars) (src : Nat) (data : Path) : Tokens → Option (Length × Tokens)
  | .symbol "(" :: .name "size_t" :: .symbol ")" :: ts => do
    let (i,n,rest) ← field vars ts
    guard (i == src)
    return (.counted n,rest)
  | .name "sizeof" :: .symbol "(" :: ts => do
    let (i,path,.symbol ")" :: .symbol "/" :: .name "sizeof" :: .symbol "(" :: ts) ← field vars ts | none
    let (j,elt,.symbol "[" :: .number 0 :: .symbol "]" :: .symbol ")" :: rest) ← field vars ts | none
    guard (i == src && j == src && path == data && elt == data)
    return (.array,rest)
  | _ => none

private def span (vars : Vars) (text : Bool) (ts : Tokens) : Option (Expr × Tokens) := do
  let (src,data,.symbol "," :: ts) ← field vars ts | none
  let (n,.symbol "}" :: rest) ← length vars src data ts | none
  return (.field src (.span text data n),rest)

def part (vs : Vars) (member : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let (.field p name,rest) ← place ts | none
  guard (name == member)
  return (← vs.id? p,rest)

private def indexed (vars : Vars) (ptr : Bool) (ts : Tokens) : Option (Expr × Tokens) := do
  let (ty,.symbol "*" :: .symbol ")" :: ts) ← recordType ts | none
  guard (ptr || ty == "vv_bytes")
  let (v,.symbol ")" :: .symbol "[" :: ts) ← part vars "data" ts | none
  let (index,.symbol "]" :: ts) ← Scalar.Parser.expression {} ts | none
  return (.item v (if ptr then .record ty else .text) (← operand vars index),ts)

private def direct (ty : CType) (path : Path) : Option Projection :=
  match ty with
  | .flag => some (.flag path)
  | .object _ => some (.pointer path)
  | .text => some (.descriptor true path)
  | .sequence => some (.descriptor false path)
  | .word => some (.word path)
  | .lowWord | .vector | .owner | .product .. => none

def ordinary (vars : Vars) (ty : CType) (e : Scalar.Expr) : Option Expr := do
  if ty == .lowWord then return .truncate e
  if let .binary .band (.cast .u32 lhs) (.cast .u32 rhs) := e then
    if let some (.reg i) := operand vars lhs then
      if vars.type? i == some .lowWord then
        let .lit k ← operand vars rhs | none
        return .mask32 i k
  if let some x := operand vars e then return .value x
  match e with
  | .cast .u64 (.load (.outer obj)) =>
    if let some i := vars.id? obj then return .fromFlag i
    let (src,fields) ← path vars obj
    return .field src (.word fields)
  | .load (.outer obj) =>
    if let .field p "len" := obj then
      if let some i := vars.id? p then return .length i
    let (src,fields) ← path vars obj
    return .field src (← direct ty fields)
  | .literal .int z =>
    guard (ty == .flag && (z == 0 || z == 1))
    return .literal (z != 0)
  | .binary .ne x y =>
    let .reg a ← operand vars x | none
    let .reg b ← operand vars y | none
    return .different a b
  | term => return .numeric term

private def scalarExpression (vars : Vars) (ty : CType) (ts : Tokens) : Option (Expr × Tokens) := do
  let (e,ts) ← Scalar.Parser.expression {} ts
  return (← ordinary vars ty e,ts)

def expression (vars : Vars) (ty : CType) : Tokens → Option (Expr × Tokens)
  | .symbol "(" :: .name "vv_slice" :: .symbol ")" :: .symbol "{" :: ts => span vars false ts
  | .symbol "(" :: .name "vv_bytes" :: .symbol ")" :: .symbol "{" :: .symbol "(" ::
      .name "const" :: .name "uint8_t" :: .symbol "*" :: .symbol ")" :: ts => span vars true ts
  | .symbol "&" :: .symbol "(" :: .symbol "(" :: .name "const" :: ts => indexed vars true ts
  | .symbol "(" :: .symbol "(" :: .name "const" :: ts => indexed vars false ts
  | .symbol "&" :: ts => do
    let (src,fields,ts) ← field vars ts
    return (.field src (.address fields),ts)
  | ts => scalarExpression vars ty ts

def assign (vars : Vars) (ts : Tokens) : Option (Nat × Expr × String × Tokens) := do
  let (p,.symbol "=" :: ts) ← place ts | none
  let dst ← vars.id? p
  let (e,.symbol ";" :: ts) ← expression vars (← vars.type? dst) ts | none
  let (next,ts) ← Scalar.Parser.jump ts
  return (dst,e,next,ts)

end Vive.C.Mapped.Body.Parser
