-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Ambient.Formula.Adapter

/-!
# The private native helper of an ambient formula call

The first scope marker selects strict contraction or driver
evaluation. A scalar helper returns its single formula directly.
An aggregate helper declares its named result fields, computes them
in order, then returns the completed aggregate. Function parameters
are positional scalar values of the precise C input kinds.
-/

namespace Vive.C.Floating.Ambient.Formula

open IEEE IEEE.Ambient.Formula
open Reader

inductive Return where
  | scalar (kind : FormulaResult)
  | aggregate (name : String) (kinds : List FormulaResult)

def Return.kinds : Return → List FormulaResult
  | .scalar t => [t]
  | .aggregate _ ts => ts

def fieldName (i : Nat) := "r" ++ toString i

def member (i : Nat) : Read Unit := do
  keyword "values"
  punct "."
  keyword (fieldName i)

def structureName : Read String := do
  keyword "struct"
  let n ← name
  guard (Scalar.Lexer.identifier n)
  return n

def structureType (n : String) : Read Unit := do guard ((← structureName) = n)

private def fieldTypes (p : Precision) (i : Nat) : Nat → Read (List FormulaResult)
  | 0 => failure
  | n+1 => do
    if (← get).head? = some (.symbol "}") then return []
    let k ← named (resultKind p)
    keyword (fieldName i)
    punct ";"
    return k :: (← fieldTypes p (i+1) n)

private def aggregate (p : Precision) : Read (String × List FormulaResult) := do
  let n ← structureName
  punct "{"
  let kinds ← fieldTypes p 0 (← get).length
  guard (2 ≤ kinds.length)
  punct "}"
  punct ";"
  return (n,kinds)

private def header (p : Precision) : Read Return := do
  let struct ← (some <$> aggregate p) <|> pure none
  keyword "static"
  keyword "VV_IEEE_NATIVE_LEAF"
  match struct with
  | none => return .scalar (← named (resultKind p))
  | some (n,ks) =>
    structureType n
    return .aggregate n ks

private def declarations (i : Nat) : Nat → Read (List InputKind)
  | 0 => failure
  | fuel+1 => do
    let k ← named inputKind
    keyword (inputName i)
    if (← get).head? = some (.symbol ")") then return [k]
    punct ","
    return k :: (← declarations (i+1) fuel)

def params : Read (List InputKind) := paren do
  (do keyword "void"; pure []) <|> declarations 0 (← get).length

private def fill (s : Scope) (i : Nat) (k : FormulaResult) : Read Expression := do
  member i
  punct "="
  let e ← checked s k
  punct ";"
  return e

private def body (s : Scope) : Return → Read (List Expression)
  | .scalar k => do
    keyword "return"
    let value ← checked s k
    punct ";"
    return [value]
  | .aggregate tag kinds => do
    structureType tag
    keyword "values"
    punct ";"
    let results ← kinds.zipIdx.mapM fun (k,i) => fill s i k
    keyword "return"
    keyword "values"
    punct ";"
    return results

structure Helper where
  symbol : String
  result : Return
  inputs : List InputKind
  terms : List Expression
  policy : Style

def helper (p : Precision) : Read Helper := do
  let strict ← (do keyword "VV_IEEE_CONTRACT_BEGIN"; pure true) <|>
    (do keyword "VV_IEEE_NATIVE_BEGIN"; pure false)
  let result ← header p
  let f ← name
  let inputs ← params
  punct "{"
  let terms ← body {precision:=p,inputs} result
  punct "}"
  keyword (if strict then "VV_IEEE_CONTRACT_END" else "VV_IEEE_NATIVE_END")
  return ⟨f,result,inputs,terms,if strict then .strictCall else .driver⟩

end Vive.C.Floating.Ambient.Formula
