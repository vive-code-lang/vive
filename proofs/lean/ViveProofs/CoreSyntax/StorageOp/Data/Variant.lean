-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Data.Assignment
import ViveProofs.CoreSyntax.StorageOp.Data.Lookup
import Vive.Core.Check.Operands

/-! A variant transfer follows its declared case ordinal and
    instantiated payload types. A loaned case borrows each
    declared payload, and opening may use an exposed case. -/
namespace ViveProofs.CoreSyntax.StorageOp.Data
open Vive.Core
open Check (OperandScope)

inductive Receiver (opening : Bool) : Ty → String → List Ty → Bool → Prop
  | direct : Receiver opening (.named name args) name args false
  | borrowed (allows : opening) : Receiver opening (.ref (.named name args)) name args true

def payload (borrow : Bool) (f : Field × Nat) := if borrow then f.1.ty.ref else f.1.ty

def Case (rs : List Record) (origin : String) (t : Ty) (opening : Bool)
    (arm : String) (tag : Nat) (borrow : Bool) (ts : List Ty) :=
  ∃ name args r, Receiver opening t name args borrow ∧ First rs Record.name name r ∧
    (Open origin r ∨ opening ∧ r.openCases) ∧ Index (r.cases.map Prod.fst) arm tag ∧
    ts = (r.caseFields args tag).map (payload borrow)

def Variant (rs : List Record) (s : OperandScope) (opening : Bool) (base arm : String) (ws : List String) (op : Op) :=
  ∃ i tag borrow ts ids, SystemOp.Place s base i ∧ Case rs s.decl.origin (s.slot i).ty opening arm tag borrow ts ∧
    Assignment s ts ws ids ∧ (i::ids).Nodup ∧ (if opening then Op.caseOf i tag ids borrow else Op.inject i tag ids) = op

def borrowed (opening : Bool) (t : Ty) := opening && (t matches .ref _)

theorem receiver_iff :
    ((if borrowed opening t then t.referent else t) = Ty.named name args ∧ borrowed opening t = flag) ↔
      Receiver opening t name args flag := by
  constructor
  · rintro ⟨h,rfl⟩
    cases opening <;> cases t <;> cases h <;> first | exact .direct | exact .borrowed rfl
  · intro h
    cases h with
    | direct => cases opening <;> exact ⟨rfl,rfl⟩
    | borrowed yes => rw [yes]; exact ⟨rfl,rfl⟩

end ViveProofs.CoreSyntax.StorageOp.Data
