-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Slot
import Vive.Core.IR.Grants
import Vive.Core.IR.Operation
import Vive.Core.IR.WordEquality
import Vive.Core.Typing.Objects

namespace Vive.Core

deriving instance DecidableEq for PlacePath, RefRelation, WordTable
deriving instance DecidableEq for IntFn, IntOp, OpenFn, IEEE.Binary, ScalarOp
deriving instance DecidableEq for HostView.Operation, Memory.Program, IR.BankOp
deriving instance DecidableEq for AtomicLibrary.Op, Interface.Settlement.Action, ProtocolLibrary.Op, Vive.Std.ProtocolOp
deriving instance DecidableEq for ObjectOp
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

local syntax "derive_operation_eq" : command

open Lean in
open scoped Operation in
set_option compiler.extract_closed false in
macro_rules
| `(derive_operation_eq) => do
  let mut tags := #[]
  let mut decoders := #[]
  let mut values := #[]
  let mut tuples := #[]
  for (name,arity) in operation_cases% do
    let id := mkIdent (.mkSimple name)
    let fields := (Array.range arity).map fun i => mkIdent (.mkSimple s!"a{i}")
    let tuple ← match fields.toList.reverse with
      | [] => `(())
      | last :: rest => rest.foldlM (fun acc x => `(($x:ident,$acc:term))) (← `($last:ident))
    let cons ← `(.$id:ident $fields:ident*)
    let decode ← if fields.isEmpty then `(fun (_ : Unit) => $cons) else `(fun | $tuple => $cons)
    tags := tags.push id
    decoders := decoders.push decode
    values := values.push cons
    tuples := tuples.push tuple
  let tag := mkIdent `OpTag
  `(
    private inductive $tag:ident where
      $[| $tags:ident]*
      deriving DecidableEq
    private def ofTag (c : $tag) : Schema :=
      match c with $[| .$tags:ident => schema $decoders:term]*
    private def encode (x : Op) : {k : Key ofTag // build k = x} :=
      match x with $[| $values:term => ⟨⟨.$tags:ident, $tuples:term⟩, rfl⟩]*
    instance : DecidableEq Op := fromKey encode)

derive_operation_eq

deriving instance DecidableEq for IR.Instruction
deriving instance DecidableEq for ByteLiteral, ByteSource, IR.Grants, IR.CapabilityFrame
end Vive.Core
