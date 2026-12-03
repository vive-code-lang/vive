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

structure View where
  name : String
  bounds : Option (Scalar × Scalar) := none
  measure : Bool := false

structure Inputs where
  words : List (Nat × Scalar) := []
  views : List (Nat × View) := []

private def formals (t : Surface.TypeEnv) (ty : Surface.FunctionType) : Result Borrowed.Formals :=
  ty.params.toList.flatMapM fun (n,param) => do
    if let .view k := param then return [.view n k]
    return List.replicate (← Shape.read t param).width .word

private def actual (index : Nat) := Scalar.project ⟨index,.atom .word⟩ (.var .actuals)

/-- An explicit window contributes its endpoints to the packet. A
    readonly borrow of a mutable argument has the full measured extent. -/
private def view (caller : Surface.CheckedFunction) (i : Nat) (ty : Surface.ViewKind) (loan : Loan) : View × Nat :=
  if loan.window then (⟨loan.name,some (actual i,actual (i+1)),false⟩,i+2)
  else if ty == .bytes && caller.params.toList.lookup loan.name == some (.view .mutableBytes) then
    (⟨loan.name,some (.lit 0,.var (.extent loan.name)),true⟩,i)
  else (⟨loan.name,none,false⟩,i)

private def read (caller : Surface.CheckedFunction) (i : Nat) :
    Borrowed.Formals → List Nat → List Loan → Result Inputs
  | [],[],[] => .ok {}
  | .word::fs,h::hs,loans => do
    let args ← read caller (i+1) fs hs loans
    return {args with words := (h,actual i) :: args.words}
  | .view _ k::fs,h::hs,v::vs => do
    let (range_,j) := view caller i k v
    let args ← read caller j fs hs vs
    return {args with views := (h,range_) :: args.views}
  | _,_,_ => .error "service argument shape mismatch"

def inputs (caller : Surface.CheckedFunction) (t : Surface.TypeEnv) (ty : Surface.FunctionType)
    (homes : Option (List Nat)) (loans : List Loan) : Result (Inputs × Nat) := do
  let schema ← formals t ty
  let args ← read caller 0 schema (homes.getD (List.range schema.length)) loans
  return (args,schema.length)

def View.measurement (v : View) (body : Scalar) :=
  if v.measure then Scalar.withVar (.extent v.name) (.invoke (.access v.name .length) []) body else body

def Inputs.bind (args : Inputs) (body : Scalar) :=
  let term := args.words.foldr (fun (i,w) body => Scalar.withVar (.slot i) w body) body
  args.views.foldr (fun (_,v) b => v.measurement b) term

def Inputs.access (args : Inputs) (i : Nat) (op : Access) (operands : List Scalar := []) : Result Scalar := do
  let some v := args.views.lookup i | throw "expected a supplied view"
  match v.bounds with
  | some (lo,hi) => return .invoke (.access v.name (.within op)) (lo::hi::operands)
  | none => return .invoke (.access v.name op) operands

end Services

end Vive.Compiler.Correspondence.Lexical
