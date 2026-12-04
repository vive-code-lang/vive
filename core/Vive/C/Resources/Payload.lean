-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Storage
import Vive.C.Resources.Path
import Vive.C.Mapped.Owners.Model

/-! The physical fields of a resource value. Each owner descriptor
retains its allocation identity and current initialized cells. -/
namespace Vive.C.Resources

open Mapped.Owners (Buffer)

mutual
inductive Payload where
  | raw (bytes : List UInt8)
  | vacant
  | word (x : UInt64)
  | owner (v : Buffer)
  | aggregate (members : Payloads)
  | nullCell
  | niche (key : Path) (values : Payloads)
  | tagged (tag start : Nat) (members : Payloads)
  | cell (address : Nat) (child : Payload)
  | storage (reservation : Storage) (cells : Payloads)
  deriving Repr,DecidableEq,Inhabited

inductive Payloads where
  | nil
  | cons (head : Payload) (rest : Payloads)
  deriving Repr,DecidableEq,Inhabited
end

def Payloads.toList : Payloads → List Payload
  | .nil => []
  | .cons x xs => x :: xs.toList

def Payloads.ofList : List Payload → Payloads
  | [] => .nil
  | x :: xs => .cons x (ofList xs)

def Payload.pack (items : List Payload) := Payload.aggregate (.ofList items)

def Payload.unpack : Payload → Option (List Payload)
  | .aggregate items => some items.toList
  | _ => none

@[simp] theorem Payloads.roundtrip (xs : List Payload) : (Payloads.ofList xs).toList = xs := by
  induction xs <;> simp_all [ofList,toList]

@[simp] theorem Payload.items_pack (xs : List Payload) : (Payload.pack xs).unpack = some xs := by
  simp [pack,unpack]

def Payload.address? (x : Payload) : Path → Option (Option Nat)
  | [] => match x with
    | .nullCell => some none
    | .cell addr _ => some (some addr)
    | _ => none
  | sel :: tail => do
    let cells ← x.unpack
    let child ← cells[sel.ordinal]?
    child.address? tail

end Vive.C.Resources
