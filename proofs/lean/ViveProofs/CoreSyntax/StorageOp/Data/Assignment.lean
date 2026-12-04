-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Scope

/-! An assignment lists the precise indexed slot matching each
    required type. Types, names and indices have equal lengths. -/
namespace ViveProofs.CoreSyntax.StorageOp.Data
open Vive.Core
open Check (OperandScope)
open SystemOp (Typed typed_iff)

def Assignment (s : OperandScope) : List Ty → List String → List Nat → Prop
  | [],[],[] => True
  | t::ts, n::ns, i::ids => Typed s n t i ∧ Assignment s ts ns ids
  | _,_,_ => False

namespace Assignment

theorem length (h : Assignment s ts ws ids) : ws.length = ts.length ∧ ids.length = ts.length := by
  induction ts generalizing ws ids with
  | nil => cases ws <;> cases ids <;> first | exact ⟨rfl,rfl⟩ | contradiction
  | cons _ _ ih =>
    cases ws <;> cases ids <;> try contradiction
    simpa using ih h.2

theorem lexical_on (registers : NamesOn s ws) (h : Assignment s ts ws ids) : ∀ w ∈ ws, Place w := by
  induction ts generalizing ws ids with
  | nil => cases ws <;> cases ids <;> first | contradiction | simp
  | cons _ _ ih =>
    cases ws <;> cases ids <;> try contradiction
    exact List.forall_mem_cons.mpr ⟨(registers.get _).typed h.1,ih registers.tail h.2⟩

theorem lexical (registers : Names s) (h : Assignment s ts ws ids) : ∀ w ∈ ws, Place w :=
  lexical_on (registers.on _) h

theorem combined (xs : List α) (ty : α → Ty) (s : OperandScope) :
    (ws.length = xs.length ∧ (xs.zip ws).mapM (fun (f,n) => s.typed n (ty f)) = .ok ids) ↔
      Assignment s (xs.map ty) ws ids := by
  induction xs generalizing ws ids with
  | nil => cases ws <;> cases ids <;> simp [Assignment,pure,Except.pure]
  | cons f fs ih =>
    cases ws <;> cases ids <;>
      simp [Assignment,←ih,List.mapM_cons,Header.bind_iff,typed_iff,pure,Except.pure,and_assoc,and_left_comm]

theorem separate (fs : List Field) (s : OperandScope) :
    (ws.length = fs.length ∧ ws.mapM s.index = .ok ids ∧ ∀ p ∈ ids.zip fs, (s.slot p.1).ty = p.2.ty) ↔
      Assignment s (fs.map Field.ty) ws ids := by
  induction fs generalizing ws ids with
  | nil => cases ws <;> cases ids <;> simp [Assignment,pure,Except.pure]
  | cons f fs ih =>
    cases ws <;> cases ids <;>
      simp [Assignment,←ih,List.mapM_cons,Header.bind_iff,Typed,SystemOp.Place,pure,Except.pure,and_assoc,and_left_comm]

theorem uniform (n : Nat) (s : OperandScope) :
    (ws.length = n ∧ ws.mapM (s.typed · t) = .ok ids) ↔ Assignment s (List.replicate n t) ws ids := by
  induction n generalizing ws ids with
  | zero => cases ws <;> cases ids <;> simp [Assignment,pure,Except.pure]
  | succ n ih =>
    cases ws <;> cases ids <;>
      simp [Assignment,List.replicate_succ,←ih,List.mapM_cons,Header.bind_iff,typed_iff,pure,Except.pure,and_assoc,and_left_comm]

end Assignment
end ViveProofs.CoreSyntax.StorageOp.Data
