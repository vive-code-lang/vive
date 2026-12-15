-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Fields
import Vive.C.Mapped.Vectors.Parser
import Vive.C.Mapped.Owners.Parser
import Vive.C.Mapped.Worker.Parser.Wrapped
import Vive.C.Mapped.Worker.Types
import Vive.C.Scalar.Header.WordHelper

namespace Vive.C.Mapped.Body.Parser
open Scalar (Tokens)

def comparison (vs : Vars) (e : Scalar.Expr) : Option Test := do
  let .binary op x y := e | none
  let cmp ← match op with
    | .eq => some Vive.Core.IR.Cmp.eq
    | .lt => some .lt
    | .le => some .le
    | _ => none
  let a ← operand vs x
  let b ← operand vs y
  if let (.eq,.reg i,.reg j) := (cmp,a,b) then
    if vs.type? i == some .flag then return .flagEq i j
  return .cmp cmp a b

def extent (vs : Vars) : Scalar.Expr → Option Nat
  | .load (.outer (.field p "len")) => vs.id? p
  | _ => none

private def text (vs : Vars) (ts : Tokens) : Option (Test × Tokens) := do
  let (lens,.symbol "&&" :: .symbol "(" :: .symbol "!" :: ts) := ts.span (· != .symbol "&&") | none
  let (.binary .eq x y,[]) ← Scalar.Parser.expression {} lens | none
  let a ← extent vs x
  let b ← extent vs y
  let (size,.symbol "||" :: .symbol "!" :: .name "memcmp" :: .symbol "(" :: ts) := ts.span (· != .symbol "||") | none
  let (n,[]) ← part vs "len" size | none
  let (first,.symbol "," :: ts) ← part vs "data" ts | none
  let (other,.symbol "," :: ts) ← part vs "data" ts | none
  let (count,.symbol ")" :: .symbol ")" :: .symbol ")" :: rest) ← part vs "len" ts | none
  guard (a == n && a == first && b == other && a == count)
  return (.equal a b,rest)

private def branch (vs : Vars) (ts : Tokens) : Option (Block × Tokens) := do
  if let some (test,tail) := text vs ts then
    let (y,tail) ← Scalar.Parser.jump tail
    let (n,tail) ← Scalar.Parser.jump tail
    return (.branch test y n,tail)
  let (test,.symbol ")" :: ts) ← Scalar.Parser.expression {} ts | none
  let (target,ts) ← Scalar.Parser.jump ts
  if let .unary .logicalNot (.binary .lt idx size) := test then
    let (dst,.item src elem i,next,rest) ← assign vs ts | none
    guard ((← operand vs idx) == i && (← extent vs size) == src)
    return (.get dst src elem i next target,rest)
  let (other,rest) ← Scalar.Parser.jump ts
  return (.branch (← comparison vs test) target other,rest)

/-- Passing a restricted pointer by name forwards the borrowed cell.
Taking the address of a local or of *param has the same interpretation. -/
def actual (vs : Vars) (a : Scalar.Actual) : Option Actual := do
  if let some i := vs.id? a.place then return ⟨i,if a.pointer then .address else .value⟩
  guard (!a.pointer)
  let i ← vs.id? (.deref a.place)
  return ⟨i,.address⟩

def argument (vs : Vars) : Scalar.TokenReader Actual := fun ts => do
  if let some (ty,place,tail) := Scalar.Parser.scalarTemporary ts then
    let i ← vs.id? place
    let carrier ← CType.scalar ty
    guard (vs.type? i == some carrier)
    return (⟨i,.temporary⟩,tail)
  let (arg,tail) ← Scalar.Parser.actual ts
  return (← actual vs arg,tail)

def invoke (site : Scalar.Invocation Actual) (fault? : Option String := none) : Block :=
  .call ⟨site.symbol,site.args,site.yes,site.no,fault?⟩

private def aggregate (vs : Vars) (ts : Tokens) : Option (Block × Tokens) := do
  let (f,tail) ← Scalar.Parser.fragment ts
  let row ← Scalar.Fields.readWith vs.id? f
  let i := row.base
  let ids := row.args
  if let some tag := row.tag then
    return (match row.miss with
      | none => .inject i tag row.first ids row.next
      | some no => .extract i row.first ids row.next (some (tag,no)),tail)
  if !row.pack && (vs.type? i matches some (.product _ (.arms ..))) then
    return (.extract i row.first ids row.next none,tail)
  guard (vs.type? i matches some (.product _ (.fields _)))
  return (.product ⟨row.pack,i,ids,row.first⟩ row.next,tail)

def block (vs : Vars) (ts : Tokens) : Option (Block × Tokens) := do
  if vs.any (·.ty == .vector) then
    if let some (op,tail) := Vectors.Parser.operation vs ts .vector then return (.owner (.vector op),tail)
  if vs.any (·.ty == .owner) then
    if let some (op,tail) := Owners.Parser.operation vs ts then return (.owner op,tail)
  if let some (site,rest) := Scalar.Parser.invocationWith (argument vs) ts then
    return (invoke site,rest)
  match ts with
  | .symbol "{" :: _ => do
    let (f,rest) ← Scalar.Parser.fragment ts
    return (.fragment f,rest)
  | .name "return" :: .name "true" :: .symbol ";" :: rest => return (.ret true,rest)
  | .name "return" :: .name "false" :: .symbol ";" :: rest => return (.ret false,rest)
  | .name "if" :: .symbol "(" :: rest => branch vs rest <|> aggregate vs ts
  | _ =>
    if let .symbol directive :: rest := ts then
      if directive == expanded then return ← expandedMove vs rest
    if let some (target,rest) := Scalar.Parser.jump ts then return (.jump target,rest)
    if vs.any (fun v => v.ty matches .product ..) then
      if let some res := aggregate vs ts then return res
    let (dst,rhs,next,rest) ← assign vs ts
    return (.assign dst rhs next,rest)

end Vive.C.Mapped.Body.Parser
