-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Staged
import Vive.C.Objects.Operands

namespace Vive.C.Mapped.Body.Snapshots
open Public (Stage Formal)
open Read

inductive Check where
  | ready (name : String)
  | tags (object : Objects.Path) (count : Nat)
  | field (path : Objects.Path) (test : Objects.Test)
  deriving Repr,DecidableEq

structure TestCase where
  active : List (Objects.Path × Nat)
  check : Check
  deriving Repr,DecidableEq

private def ready : Read Check := do
  let name ← after "!" named
  skip "->ready"
  return .ready name

private def variant : Read Objects.Path := do
  let .member obj "tag" ← Objects.Parser.path | failure
  return obj

private def tags : Read Check := do
  let obj ← variant
  return .tags obj (← after ">=" number)

private def leaf : Read Check := do
  let x ← Objects.Parser.comparison
  return .field x.path x.comparison

private def arm : Read (Objects.Path × Nat) := do
  let obj ← variant
  return (obj,← after "==" number)

private def checks (active : List (Objects.Path × Nat)) : Nat → Read (List TestCase)
  | 0 => failure
  | n+1 => do
    unless ← accept "if (" do return []
    let here ← if let some gate ← optional arm then do
      let xs ← after ") {" (checks (active ++ [gate]) n)
      skip "}"
      guard (!xs.isEmpty)
      pure xs
    else do
      let check ← ready <|> tags <|> leaf
      skip ") return false;"
      pure [TestCase.mk active check]
    return here ++ (← checks active n)

private def extent (x : String) : Read PUnit := do
  equal named x
  equal (after ", sizeof *" named) x

private def ranges (args : List Formal) (dst : String) : Read PUnit := do
  after "if (!vv_byte_range_valid(" (extent dst)
  skip ")) return false;"
  for a in args do
    if let some ty := a.value then
      equal (after "if ((uintptr_t)" named) a.name
      equal (after "% alignof(" named) ty
      skip ")) return false;"
  for a in args do
    if a.value.isSome then
      after "if (!vv_byte_range_valid(" (extent a.name)
      after ") || vv_byte_ranges_overlap(" (extent a.name)
      after "," (extent dst)
      skip ")) return false;"

structure Adapter where
  name : String
  target : String
  inputs : List Formal
  pointers : List Bool
  result : Formal
  checks : List TestCase
  stage : Stage
  status : Scalar.StatusTest
  deriving Repr,DecidableEq

private def body (name : String) (xs : List Formal) (out : Formal) : Read Adapter := do
  ranges xs out.name
  let tests ← checks [] ((← get).length+1)
  let (target,pointers,stage,status) ← Public.commit name xs out
  return ⟨name,target,xs,pointers,out,tests,stage,status⟩

def parse (text : String) : Option Adapter := do
  let (name,xs,out,ts) ← Public.header text
  guard (xs.any (·.value.isSome))
  complete (body name xs out) ts

/-- The caller provides addresses and the layout of each declared C type.
Readiness is independent of the payload so an empty snapshot need not
have initialized members. -/
structure Caller where
  address : String → UInt64
  size : String → UInt64
  align : String → UInt64
  ready : String → Option UInt8
  data : String → Option Datum

def Caller.span (f : Caller) (v : Formal) : Core.ByteRanges.View := ⟨f.address v.name,f.size v.type_,if v.output then .write else .read⟩

def fits (arg : Formal) (f : Caller) (h : Views.Helpers) (out : Core.ByteRanges.View) :=
  match arg.value with
  | none => true
  | some ty =>
    let src := f.span arg
    src.base % f.align ty == 0 && h.valid src && !h.overlap src out

def safeRanges (a : Adapter) (f : Caller) (h : Views.Helpers := .specified) :=
  let out := f.span a.result
  h.valid out && a.inputs.all (fits · f h out)

def Caller.read (f : Caller) : Objects.Path → Option Datum
  | .variable name | .member (.point (.variable name)) "value" => f.data name
  | .member obj member => do
    let i ← memberIndex? member
    match ← f.read obj with
    | .product xs => xs[i]?
    | .tagged _ first xs => if i < first then none else xs[i-first]?
    | _ => none
  | _ => none

def Caller.tag (f : Caller) (path : Objects.Path) : Option Nat := do
  let .tagged index .. ← f.read path | none
  return index

def Caller.raw (f : Caller) (path : Objects.Path) : Option UInt64 := do
  match ← f.read path with
  | .word n => some n
  | .flag b => some (if b then 1 else 0)
  | _ => none

def Check.passes (f : Caller) : Check → Option Bool
  | .ready name => (f.ready name).map (· != 0)
  | .tags path count => (f.tag path).map (fun t => decide (t < count))
  | .field path test => (f.raw path).map (Objects.Test.accepts · test)

def under (f : Caller) (check : Check) : List (Objects.Path × Nat) → Option Bool
  | [] => check.passes f
  | (obj,tag)::rest => do
    if (← f.tag obj) != tag then return true
    under f check rest

def admitted (f : Caller) : List TestCase → Option Bool
  | [] => some true
  | x::xs => do
    if !(← under f x.check x.active) then return false
    admitted f xs

def Adapter.admit (a : Adapter) (f : Caller) (h : Views.Helpers := .specified) :=
  if safeRanges a f h then admitted f a.checks else some false

def Adapter.supplied (a : Adapter) (f : Caller) : Cells := fun i => a.inputs[i]?.bind (f.data ∘ Formal.name)

def invoke (u : Export) (svc : Scalar.Foreign.Service σ) (f : Caller)
    (old : Option Public.Cell) (st : σ) (k : Nat) (h : Views.Helpers := .specified) : Public.Status × σ := Id.run do
  let some a := u.unit.definitions.getLast?.bind parse | return (.undefined,st)
  let some allowed := a.admit f h | return (.undefined,st)
  if !allowed then return (.returned false old,st)
  return a.stage.invoke a.inputs.length u.unit svc a.target (a.supplied f) old st k a.status

end Vive.C.Mapped.Body.Snapshots
