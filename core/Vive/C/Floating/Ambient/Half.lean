-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Ambient.Half
import Vive.C.Floating.Ambient.Reader
import Vive.C.Floating.Ambient.Formula.Store

/-!
# C definitions of ambient half conversions

The reader validates both bodies of the binary16 feature test. In
the supported body it checks the variable operand, widening guard,
cast, bit-copy helpers, destination and return. The fallback must
leave both arguments untouched and return false. The surrounding
strict scope and per-definition native markers distinguish driver
casts from casts under the calling thread’s policy. The capability and cast effects are target
parameters.
-/

namespace Vive.C.Floating.Ambient.Half

open Scalar (Variable Store)
open IEEE.Ambient (Supplied)
open IEEE.Ambient.Half (Backend Cast Policy)
open Reader

structure Adapter where
  name : String
  params : List Variable
  method : Cast
  deriving Repr

abbrev Adapter.signature (a : Adapter) :=
  a.params.map Variable.ty = (a.method.inputs ++ a.method.outputs).map storage

private inductive Region where
  | strict | native | contract
  deriving DecidableEq

private structure Context where
  ieee : Bool := false
  depth : Nat := 0
  stack : List Region := []

private def marker (s : String) : Option (Region × Bool) :=
  match s with
  | "VV_IEEE_STRICT_BEGIN" => some (.strict,true)
  | "VV_IEEE_STRICT_END" => some (.strict,false)
  | "VV_IEEE_NATIVE_BEGIN" => some (.native,true)
  | "VV_IEEE_NATIVE_END" => some (.native,false)
  | "VV_IEEE_CONTRACT_BEGIN" => some (.contract,true)
  | "VV_IEEE_CONTRACT_END" => some (.contract,false)
  | _ => none

private def advance (c : Context) (line : String) : Option Context := do
  let line := line.trim
  if line.startsWith "#if" then return {c with depth := c.depth + 1}
  if line == "#endif" then
    guard (c.depth > 0)
    return {c with depth := c.depth - 1}
  if line == "#include \"ieee.h\"" && c.depth == 0 then return {c with ieee := true}
  if let some (k,enter) := marker line then
    guard (c.ieee && c.depth == 0)
    if enter then return {c with stack := k :: c.stack}
    guard (c.stack.head? == some k)
    return {c with stack := c.stack.drop 1}
  guard (!(line.startsWith "#pragma" || line.startsWith "#define VV_IEEE_" || line.startsWith "#undef VV_IEEE_"))
  return c

def enclosing (texts : List String) (text : String) : Option Policy := do
  let mut c : Context := {}
  for prior in texts do
    if prior == text then
      guard (c.ieee && c.depth == 0)
      match c.stack with
      | [] => return .driver
      | [.strict] => return .strict
      | _ => return ← none
    c ← (prior.splitOn "\n").foldlM advance c
  none

private def scope (text : String) : Option (Bool × String) := do
  let left := "VV_IEEE_NATIVE_BEGIN\n"
  let right := "\nVV_IEEE_NATIVE_END"
  if text.startsWith left then
    guard (text.endsWith right)
    return (true, (text.drop left.length).dropRight right.length)
  return (false,text)

private def branches (text : String) : Option (String × String) := do
  let [sig,rest] := text.splitOn "\n#if VV_IEEE_HAS_BINARY16\n" | none
  let [enabled,rest] := rest.splitOn "\n#else\n" | none
  let [disabled,tail] := rest.splitOn "\n#endif\n" | none
  let frame := fun body => sig ++ "\n" ++ body ++ "\n" ++ tail
  return (frame enabled,frame disabled)

private def widening (params : List Variable) : Read Unit := do
  keyword "if"
  paren do
    operand params 0
    punct ">"
    keyword "UINT16_MAX"
  booleanReturn false

private def active (p : Policy) : Read Adapter := do
  let (symbol,params) ← parameters
  let [_,out] := params | failure
  punct "{"
  let up ← (widening params *> pure true) <|> pure false
  destination out
  punct "="
  issued do
    keyword (if up then "vv_ieee_bits32" else "vv_ieee_bits16")
    paren do
      Reader.cast (if up then "float" else "_Float16")
      keyword (if up then "vv_ieee_f16" else "vv_ieee_f32")
      paren (operand params 0)
  punct ";"
  booleanReturn true
  punct "}"
  return ⟨symbol,params,if up then .widen p else .narrow p⟩

private def inactive : Read Unit := do
  let (_,params) ← parameters
  let [x,y] := params | failure
  punct "{"
  Reader.cast "void"
  keyword x.name
  punct ";"
  Reader.cast "void"
  keyword y.name
  punct ";"
  booleanReturn false
  punct "}"

private def definition (texts : List String) (text : String) : Option Adapter := do
  let (native,body) ← scope text
  let (yes,no) ← branches body
  complete inactive no
  let outer ← enclosing texts text
  guard (!native || outer == .strict)
  complete (active (if native then .driver else outer)) yes

def read (texts : List String) (text : String) := (definition texts text).filter (fun a => decide a.signature)

theorem signature_of_read (h : read texts text = some a) : Adapter.signature a :=
  of_decide_eq_true (Option.filter_eq_some.mp h).2

def admitted (c : Cast) (x : UInt64) : Bool :=
  match c with
  | .widen _ => !(decide (65535 < x))
  | .narrow _ => true

def Adapter.Exec (a : Adapter) (env : Backend σ) (xs : List UInt64) (before : σ) (ys : Option (List UInt64)) (after : σ) :=
  Supplied a.method.inputs xs ∧ a.method.effect env (admitted a.method (xs.headD 0)) (xs.headD 0) before ys after

def publish (store : Store) (cast : Cast) : Option (List UInt64) → Option Store
  | none => some store
  | some xs => Formula.writeAll store cast.inputs.length cast.outputs xs

def Adapter.Run (a : Adapter) (env : Backend σ) (args : Store) (before : σ) (ok : Bool) (out : Store) (after : σ) :=
  ∃ xs ys, capture args 0 a.method.inputs = some xs ∧ a.Exec env xs before ys after ∧
    ys.isSome = ok ∧ publish args a.method ys = some out

end Vive.C.Floating.Ambient.Half
