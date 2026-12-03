-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.WordOps

namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Site)

private def path : Expr → Option (List String)
  | .name n => some [n.text]
  | .field base f => (path base).map (· ++ [f.text])
  | _ => none

def address (e : Expr) : Read (String × List String) := do
  let some parts := path e | throw "expected an addressable place"
  let root :: fields := (← name (".".intercalate parts)).splitOn "." | throw "missing address"
  return (root, fields)

def borrowType (e : Expr) : Read String := do
  let (root, fields) ← address e
  let some ty ← typeOf (".".intercalate (root :: fields)) | throw "missing referent type"
  return "ref<" ++ (ty.splitOn "@").head! ++ ">"

def fixed (ty : String) : Read Bool :=
  return (← read).source.environment.shapes.fixedInteger ty

def floating (ty : String) : Read Bool := do
  let param := (← read).source.body.logical.bind (·.floatParam)
  return ["f32", "f64"].contains ty || param == some ty

def constructorType? (key : String) (expected : Option String) : Read (Option (String × Option String)) := do
  let c ← read
  return Surface.Frame.constructorType? c.source.environment.shapes c.calls.nominals key expected

def typeFor : Expr → Read String
  | .propagate _ e => typeFor e
  | .unary op arg => do
    if op.text == "&" then return ← borrowType arg
    if op.text == "move" then
      let (root, fields) ← address arg
      return (← typeOf (".".intercalate (root :: fields))).getD "word"
    if op.text == "-" then return ← typeFor arg
    return "word"
  | .name n => do
    let ty := (← typeOf n.text).getD "word"
    if ← fixed ty then return ty
    return "word"
  | e@(.field ..) => do
    let (root, fields) ← address e
    return (← typeOf (".".intercalate (root :: fields))).getD "word"
  | .index base .. => do
    let some keys := path base | return "word"
    let ty := (← typeOf (".".intercalate keys)).getD ""
    let shape := (← read).source.environment.shapes.indexed? ty
    return (shape.map Prod.snd).getD "word"
  | .binary op a b => do
    if (Surface.comparison? op.text).isNone then
      let left ← typeFor a
      if ← fixed left then return left
      let right ← typeFor b
      if ← fixed right then return right
    return "word"
  | .call t _ => do
    let target := resolveTarget (← read) t.text
    if (← fixed target) && !(← read).calls.contains target then return target
    return ((← constructorType? t.text none).map Prod.fst).getD "word"
  | _ => pure "word"

def put (site : Site) (target : Option String) (value : String) : Read String := do
  let some dst := target | return value
  let ty := (← typeOf dst).getD "word"
  let from_ := (← typeOf value).getD "word"
  let scalar := (← floating from_) || ((← read).source.environment.shapes.hostType? from_).isSome
  let op := if ← fixed ty then "int.set"
    else if ty != "bool" && from_ == "bool" then "bool-word"
    else if from_ != "word" && scalar then "dup" else "set"
  effect site op [dst, value]
  return dst

def boolWord (site : Site) (src : String) : Read String := do
  if (← typeOf src) != some "bool" then return src
  let dst ← temporary
  effect site "bool-word" [dst, src]
  return dst

def borrow (site : Site) (e : Expr) (target : Option String) : Read String := do
  let (root, fields) ← address e
  let dst ← match target with | some n => pure n | none => temporary (← borrowType e)
  effect site (if fields.isEmpty then "ref.local" else "borrow.place") ([dst, root] ++ fields)
  return dst

def move (site : Site) (e : Expr) (target : Option String) : Read String := do
  let (root, fields) ← address e
  let ty := (← typeOf root).getD "word"
  match fields with
  | [] =>
    let dst ← result target ty
    effect site "move" [root, dst]
    return dst
  | [field] =>
    let [(sole, fieldTy)] ← liftM ((← read).source.environment.shapes.fields ty)
      | throw "moving one field requires a sole field"
    unless field == sole do throw "unknown field"
    let dst ← result target fieldTy
    effect site "unpack" [root, dst]
    return dst
  | _ => throw "nested field move"

def projection (e : Expr) (target : Option String) : Read String := do
  let .field base f := e | throw "expected a field access"
  let site := f.toSite
  let (root, fields) ← address e
  if fields.isEmpty then return ← put site target root
  let dst ← result target (← typeFor e)
  if fields.length > 1 && ["len", "capacity"].contains f.text then
    let view ← borrow site base none
    effect site "read.place" [dst, view, f.text]
    effect site "drop" [view]
  else if fields == ["bits"] && (← floating ((← typeOf root).getD "")) then
    effect site "fp.bits" [dst, root]
  else effect site "read.place" ([dst, root] ++ fields)
  return dst

def carrier (root : String) : Read String := do
  match (← typeOf root) with
  | some "span" => return "span"
  | some "owner" => return "owner"
  | some "ref<owner>" => return "ref"
  | some "bytes" | some "mutbytes" => return "bytes"
  | _ => throw s!"unsupported carrier at '{root}'"

/-- A zero selector chooses little-endian byte order. Each arm issues
    one read or write, using operands captured before the split. -/
def packed (site : Site) (receiver selector : String)
    (access : String → String → Read Unit) : Read Unit := do
  let [base, width] := receiver.splitOn "." | throw "expected a view and packed width"
  let root ← name base
  let le := width ++ "le"
  let be := width ++ "be"
  if let some n := selector.toNat? then
    return ← access root (if n == 0 then le else be)
  let big ← label
  let end_ ← label
  effect site "eq" [selector, "0"] (.otherwise big)
  access root le
  goto site end_
  mark site big
  access root be
  mark site end_

def load (site : Site) (base : Expr) (index : Read String) (target : Option String) : Read String := do
  let (root, fields) ← address base
  let dst ← result target
  let i ← index
  match fields with
  | [] =>
    if (← typeOf root).isNone && (← read).source.environment.tables.contains root then
      let args := if i == dst then [root, i] else [root, i, "=>", dst]
      effect site "call" args .propagate
    else effect site ((← carrier root) ++ ".load") [dst, root, i] .propagate
  | [fmt] =>
    discard <| liftM (Core.ByteLayout.parse fmt)
    effect site "bytes.read" [dst, root, i, fmt] .propagate
  | _ => throw "nested indexed access"
  return dst

def mayWrite : Expr → Bool
  | .call .. => true
  | .unary op a => op.text == "move" || mayWrite a
  | .propagate _ a | .field a _ => mayWrite a
  | .binary _ a b | .index a _ b => mayWrite a || mayWrite b
  | _ => false

private def aliasesPlace : Expr → Bool
  | .name .. | .field .. => true
  | .propagate _ a => aliasesPlace a
  | .call n _ => ["word", "Word"].contains n.text
  | _ => false

/-- Keep evidence of the read even when the source needs no copy. The
    validator checks stability over the entire intervening expression. -/
def hold (e : Expr) (src : String) (needed : Bool) : Read Surface.Frame.ScalarRead := do
  let start := (← get).program.commands.size
  if needed && aliasesPlace e then
    let some ty ← typeOf src | return {place := src, saved := src, start}
    if ["word", "bool", "u8"].contains ty || (← fixed ty) || (← floating ty) then
      let saved ← temporary ty
      effect e.site (if ty == "word" then "set" else "dup") [saved, src]
      return {place := src, saved, start}
  return {place := src, saved := src, start}

def holdBefore (e : Expr) (src : String) (rhs : Expr) : Read Surface.Frame.ScalarRead := do
  if let .unary t moved := rhs then
    if t.text == "move" then
      let (root, _) ← address moved
      return ← hold e src ((src.splitOn ".").head? == some root)
  hold e src (mayWrite rhs)

def consumes (xs : List Surface.Frame.ScalarRead) : Read Unit := do
  let stop := (← get).program.commands.size
  for x in xs do
    if x.start < stop && (← typeOf x.place).isSome then
      modify fun s => {s with program := {s.program with reads := s.program.reads.push {x with stop}}}

end Vive.Compiler.Correspondence.Framed
