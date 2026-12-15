-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.MemberNames
import Vive.C.Scalar.Parser
import Vive.C.Mapped.Worker.Parser.Declarations

/-! Read the projections, descriptor initializers and indexing operators
used in application-record workers. Source and destination names are
resolved against the actual worker declarations. -/
namespace Vive.C.Mapped.Body.Parser
open Scalar (Tokens)
open Vive.Core.IR (Arg)

/-- Resolve all selectors in a product projection from the declared
    object outwards. Borrowed host fields use the named path reader. -/
def memberPath (vars : Vars) (p : Scalar.Place) : Option (Nat × List Nat) := go p []
where
  go : Scalar.Place → List Nat → Option (Nat × List Nat)
    | .field base label,seen => do go base ((← memberIndex? label)::seen)
    | base,seen => do
      let i ← vars.id? base
      guard (vars.type? i matches some (.product _ (.fields _)))
      return (i,seen)

def operand (vars : Vars) : Scalar.Expr → Option Arg
  | .literal .u64 n => do
    guard (0 ≤ n && n < 2^64)
    return .lit n.toNat.toUInt64
  | .load (.outer p) => do return .reg (← vars.id? p)
  | _ => none

def word (vars : Vars) : Read Arg := do
  liftM (operand vars (← Scalar.Parser.expression {}))

private def length (vars : Vars) (src : Nat) (data : Path) : Read Length := do
  if ← Read.accept "(size_t)" then
    let (i,n) ← field vars
    guard (i == src)
    return .counted n
  Read.equal (Read.after "sizeof(" (field vars)) (src,data)
  Read.equal (Read.after ")/sizeof(" (field vars)) (src,data)
  Read.skip "[0])"
  return .array

private def span (vars : Vars) (text : Bool) : Read Expr := do
  let (src,data) ← field vars
  let n ← Read.after "," (length vars src data)
  Read.skip "}"
  return .field src (.span text data n)

def part (vs : Vars) (member : String) : Read Nat := do
  let .field p name ← place | failure
  guard (name == member)
  liftM (vs.id? p)

private def indexed (vars : Vars) (ptr : Bool) : Read Expr := do
  let ty ← recordType
  guard (ptr || ty == "vv_bytes")
  let v ← Read.after "*)" (part vars "data")
  let index ← Read.after ")[" (word vars)
  Read.skip "]"
  return .item v (if ptr then .record ty else .text) index

private def direct (ty : CType) (path : Path) : Option Projection :=
  match ty with
  | .flag => some (.flag path)
  | .object _ => some (.pointer path)
  | .text => some (.descriptor true path)
  | .sequence => some (.descriptor false path)
  | .word => some (.word path)
  | .lowWord | .fixed _ | .vector | .owner | .product .. => none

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
    if let .field p "tag" := obj then
      if let some i := vars.id? p then
        if vars.type? i matches some (.product _ (.arms ..)) then return .tag i
    if let .field p "len" := obj then
      if let some i := vars.id? p then return .length i
    if let .field (.field ..) _ := obj then
      if let some (i,indices) := memberPath vars obj then return .member i indices
    let (src,fields) ← path vars obj
    return .field src (← direct ty fields)
  | .literal .int z =>
    guard (ty == .flag && (z == 0 || z == 1))
    return .literal (z != 0)
  | .binary .ne x y =>
    let .reg a ← operand vars x | none
    let .reg b ← operand vars y | none
    return .different a b
  | term => return .assigned ty term

private def scalarExpression (vars : Vars) (ty : CType) : Read Expr := do
  liftM (ordinary vars ty (← Scalar.Parser.expression {}))

def expression (vars : Vars) (ty : CType) : Read Expr
  | .symbol "(" :: .name "vv_slice" :: .symbol ")" :: .symbol "{" :: ts => span vars false ts
  | .symbol "(" :: .name "vv_bytes" :: .symbol ")" :: .symbol "{" :: .symbol "(" ::
      .name "const" :: .name "uint8_t" :: .symbol "*" :: .symbol ")" :: ts => span vars true ts
  | .symbol "&" :: .symbol "(" :: .symbol "(" :: .name "const" :: ts => indexed vars true ts
  | .symbol "(" :: .symbol "(" :: .name "const" :: ts => indexed vars false ts
  | .symbol "&" :: ts => do
    let ((src,fields),ts) ← field vars ts
    return (.field src (.address fields),ts)
  | ts => scalarExpression vars ty ts

def assign (vars : Vars) (ts : Tokens) : Option (Nat × Expr × String × Tokens) := do
  let (dst,.symbol "=" :: ts) ← slot vars ts | none
  let (e,.symbol ";" :: ts) ← expression vars (← vars.type? dst) ts | none
  let (next,ts) ← Scalar.Parser.jump ts
  return (dst,e,next,ts)

end Vive.C.Mapped.Body.Parser
