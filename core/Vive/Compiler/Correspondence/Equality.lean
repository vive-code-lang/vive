-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Elab.Command
import Vive.Core.IR.Operation

namespace Vive.Core

deriving instance DecidableEq for IR.LaneOp, IR.LaneWidth, IR.Bin
deriving instance DecidableEq for PlacePath, RefRelation, WordTable
deriving instance DecidableEq for IntFn, IntOp, IEEE.Binary, ScalarOp
deriving instance DecidableEq for HostView.Operation, Memory.Program, IR.BankOp
deriving instance DecidableEq for AtomicLibrary.Op, Interface.Settlement.Action, ProtocolLibrary.Op, Vive.Std.ProtocolOp
namespace ObjectShape

mutual
  private def eqShape : ObjectShape → ObjectShape → Bool
    | .scalar a, .scalar b => a == b
    | .array i a, .array j b => i == j && eqShape a b
    | .product i a, .product j b => i == j && eqFields a b
    | _, _ => false
  private def eqFields : List ObjectShape → List ObjectShape → Bool
    | [], [] => true
    | x::xs, y::ys => eqShape x y && eqFields xs ys
    | _, _ => false
end

private theorem eqShape_iff (a b : ObjectShape) : eqShape a b = true ↔ a = b := by
  induction a using ObjectShape.rec (motive_2 := fun xs => ∀ ys, eqFields xs ys = true ↔ xs = ys) generalizing b
  case nil ys => cases ys <;> simp [eqFields]
  case cons _ _ _ _ ys => cases ys <;> simp_all [eqFields]
  all_goals cases b <;> simp_all [eqShape]

instance : DecidableEq ObjectShape := fun a b => decidable_of_iff (eqShape a b) (eqShape_iff a b)

end ObjectShape
deriving instance DecidableEq for ObjectShape.Layout, ObjectOp
deriving instance DecidableEq for CallRange, WindowSeries, WindowBorrow
/-- Each constructor packs a tuple of its own fields. The inverse is
    checked once per constructor, independently of all other cases. -/
private structure Schema where
  Fields : Type
  make : Fields → Op
  equal : DecidableEq Fields

private def schema {α : Type} [DecidableEq α] (f : α → Op) : Schema := ⟨α,f,inferInstance⟩

private abbrev Key {Tag : Type} (ofTag : Tag → Schema) := (tag : Tag) × (ofTag tag).Fields

private def build {Tag : Type} {s : Tag → Schema} (k : Key s) : Op := (s k.1).make k.2

private def keyEq {Tag : Type} [DecidableEq Tag] {s : Tag → Schema} : DecidableEq (Key s)
  | ⟨a,x⟩,⟨b,y⟩ =>
    if h : a = b then by
      subst b
      letI := (s a).equal
      exact decidable_of_iff (x = y) (by simp)
    else isFalse (fun eq => h (congrArg Sigma.fst eq))

private def fromKey {Tag : Type} [DecidableEq Tag] {s : Tag → Schema}
    (encode : (op : Op) → {k : Key s // build k = op}) : DecidableEq Op :=
  fun x y => @decidable_of_iff _ ((encode x).val = (encode y).val)
    ⟨fun h => (encode x).property.symm.trans ((congrArg build h).trans (encode y).property),
      fun h => congrArg (fun op => (encode op).val) h⟩ (keyEq _ _)

open Lean Elab Command Parser.Term in
run_cmd do
  let mut tags := #[]
  let mut schemas := #[]
  let mut keys := #[]
  for ctor in (← getConstInfoInduct ``Operation).ctors do
    let id := mkIdent (.mkSimple ctor.getString!)
    tags := tags.push (← `(Parser.Command.ctor| | $id:ident))
    let arity := (← getConstInfoCtor ctor).numFields
    let fields := (Array.range arity).map fun i => mkIdent (.mkSimple s!"a{i}")
    let tuple ← match fields.toList.reverse with
      | [] => `(())
      | last :: rest => rest.foldlM (fun acc x => `(($x:ident,$acc:term))) (← `($last:ident))
    let cons ← `(.$id:ident $fields:ident*)
    let decode ← if fields.isEmpty then `(fun (_ : Unit) => $cons) else `(fun | $tuple => $cons)
    schemas := schemas.push (← `(matchAltExpr| | .$id => schema $decode))
    keys := keys.push (← `(matchAltExpr| | $cons => ⟨⟨.$id, $tuple⟩, rfl⟩))
  let tag := mkIdent `OpTag
  elabCommand (← `(
    private inductive $tag:ident where
      $[$tags:ctor]*
      deriving DecidableEq
    private def ofTag (c : $tag) : Schema := match c with $[$schemas:matchAlt]*
    private def encode (x : Op) : {k : Key ofTag // build k = x} :=
      match x with $[$keys:matchAlt]*
    instance : DecidableEq Op := fromKey encode))

deriving instance DecidableEq for IR.Instruction
deriving instance DecidableEq for ByteLiteral, ByteSource, IR.Grants, IR.CapabilityFrame
end Vive.Core
