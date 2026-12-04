-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Resources.View

/-! A represented resource retains the source member's value
and type at each declaration ordinal. Every owner has an issued
identity and a complete initialized word array. -/
namespace ViveProofs.ABI.Resources

open Vive.C.Resources
open Vive.Core.Reference (Value)

inductive Represents : Shape → Payload → Value → Prop where
  | word : Represents .word (.word n) (.word n)
  | owner {id : Nat} {xs : Array UInt64} (fit : xs.size.toUInt64.toNat = xs.size) :
      Represents .owner (.owner ⟨some id,xs.map some⟩) (.owner id xs)
  | product (xs : List Entry) (all : ∀ e ∈ xs, Represents e.ty e.item e.value) :
      Represents (.product (.ofList (xs.map Entry.ty))) (.pack (xs.map Entry.item)) (.record (xs.map Entry.value))
  | tagged (before after_ : List Shape) (xs : List Entry)
      (fit : before.length.toUInt64.toNat = before.length)
      (all : ∀ e ∈ xs, Represents e.ty e.item e.value) :
      Represents (.tagged (.ofList (before ++ .product (.ofList (xs.map Entry.ty)) :: after_)))
        (.tagged before.length (offset before) (.ofList (xs.map Entry.item)))
        (.record (.word before.length.toUInt64 :: xs.map Entry.value))
  | array (xs : List Entry) (each : ∀ e ∈ xs,e.ty = elem) (all : ∀ e ∈ xs, Represents e.ty e.item e.value) :
      Represents (.array xs.length elem) (.pack (xs.map Entry.item)) (.record (xs.map Entry.value))
  | store (d : Storage) (data : List Payload) (xs : List Entry) (v : Value)
      (view : View d data xs v) (ready : d.readable data.length)
      (same : ∀ e ∈ xs,e.ty = elem) (all : ∀ e ∈ xs, Represents e.ty e.item e.value) :
      Represents (.store d.kind elemName visit elem) (.storage d (.ofList data)) v

def Performs (t : Shape) (x : Payload) := t.plan.run x = some (x.cleared,x.trace)

end ViveProofs.ABI.Resources
