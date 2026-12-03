-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Services.Contract
import Vive.Compiler.Correspondence.Lexical.Borrowed.Frontend

/-! The ordinary outcome protocol uses either a declared singleton or the
    published word lanes. The constructor ordinal and payload capacity
    come from the client's own type. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core (Result)
namespace Services

abbrev Return := Bool → Result Scalar

def slot (i : Nat) := Scalar.var (.slot i)

def payload (types : Surface.TypeEnv) (out : Array Surface.Ty) (positions : List Nat) : Result (List Scalar) := do
  if out.size = positions.length then return positions.map slot
  if let (#[ty],[]) := (out,positions) then
    if let some d := types.domain ty then
      if d.lower = d.upper then return [.lit (SignedWord.encode d.lower)]
  throw "expected the declared output words or a singleton payload"

def publish (shape : Shape) (ord : Nat) (fields : List Scalar) :=
  Scalar.restrict shape (.variant ord (shape.width-1) fields)

theorem publish_value (h : Scalar.operands vars fields = .done (some payloadWords)) :
    let packet := Packet.pack (shape.width-1) ord.toUInt64 0 payloadWords
    (publish shape ord fields).value vars = .done (if shape.contains packet then some packet else none) := by
  simp only [publish,Scalar.value,h]
  rfl

def packed (t : Surface.TypeEnv) (ty : Surface.Ty) (raw : Core.Proc) : Return := fun ok => do
  let shape ← Shape.read t ty
  let tag := if ok then "Ok" else "Err"
  let arms := t.alternatives ty
  let some ordinal := arms.findIdx? (·.1 == tag) | throw s!"missing result alternative '{tag}'"
  let live := if ok then raw.yes else raw.no
  let homes := raw.args.zipIdx.filterMap fun (x,i) =>
    if !x.live && live.contains x.name then some i else none
  let words ← payload t arms[ordinal]!.2 homes
  return publish shape ordinal words

def order (sig : Surface.FunctionType) (raw : Core.Proc) : Result (List Nat) :=
  sig.params.toList.mapM fun (n,_) => do
    let some i := raw.args.findIdx? (fun slot => slot.live && slot.name == n)
      | throw s!"missing live input '{n}'"
    return i

def projected (result : Shape) (locations : List Nat) : Return := fun ok =>
  .ok (if ok then .restrict result (.tuple (locations.map slot)) else .refuse)

structure Inputs where
  words : List (Nat × Scalar) := []
  views : List (Nat × Loan) := []

private def formals (t : Surface.TypeEnv) (ty : Surface.FunctionType) : Result Borrowed.Formals :=
  ty.params.toList.flatMapM fun (n,param) => do
    if let .view k := param then return [.view n k]
    return List.replicate (← Shape.read t param).width .word

private def read (i : Nat) : Borrowed.Formals → List Nat → List Loan → Result Inputs
  | [],[],[] => .ok {}
  | .word::fs,h::hs,loans => do
    let term := Scalar.project ⟨i,.atom .word⟩ (.var .actuals)
    let args ← read (i+1) fs hs loans
    return {args with words := (h,term) :: args.words}
  | .view _ _::fs,h::hs,v::vs => do
    if v.window then throw "expected a whole incoming view"
    let args ← read i fs hs vs
    return {args with views := (h,v) :: args.views}
  | _,_,_ => .error "service argument shape mismatch"

def inputs (t : Surface.TypeEnv) (ty : Surface.FunctionType) (homes : Option (List Nat)) (loans : List Loan) :
    Result (Inputs × Nat) := do
  let schema ← formals t ty
  let args ← read 0 schema (homes.getD (List.range schema.length)) loans
  return (args,schema.length)

def Inputs.bind (args : Inputs) (body : Scalar) :=
  args.words.foldr (fun (i,w) body => Scalar.withVar (.slot i) w body) body

def Inputs.access (args : Inputs) (i : Nat) (op : Access) (operands : List Scalar := []) : Result Scalar := do
  let some loan := args.views.lookup i | throw "expected a supplied view"
  return .invoke (.access loan.name op) operands

end Services

end Vive.Compiler.Correspondence.Lexical
