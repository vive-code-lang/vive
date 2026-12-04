-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.Resolve
import ViveProofs.CoreSyntax.View.Bank
import ViveProofs.CoreSyntax.SystemOp.Dispatch
import ViveProofs.CoreSyntax.StorageOp.Direct

/-! The qualified import and bank routes are interpreted in
    the procedure's own declaration and slot environment. -/
namespace ViveProofs.CoreSyntax.StorageOp.Resolver
open Vive.Core
open Check (OperandScope resolveOp)
open Vive.Std.Primitives (lower)
open Vive.Frontend (bankOperation)

def Imported (s : OperandScope) (words : List String) (op : Op) :=
  ∃ cmd, Protocol.Command (SystemOp.names s.decl) words cmd ∧ cmd.library ∈ s.decl.imports ∧ op = .protocol cmd

def Bank (s : OperandScope) (words : List String) (op : Op) :=
  ∃ b, BankForm (SystemOp.names s.decl) words b ∧ op = .bank b

theorem imported_iff (s : OperandScope) :
    (do return Op.protocol (← lower s.decl.imports (SystemOp.names s.decl) ws)) = .ok op ↔ Imported s ws op := by
  simp only [Imported,Header.bind_iff,Protocol.lower_iff,pure,Except.pure,Except.ok.injEq,and_assoc]
  simp only [eq_comm]

theorem bank_iff (s : OperandScope) :
    (do return Op.bank (← bankOperation (SystemOp.names s.decl) ws)) = .ok op ↔ Bank s ws op := by
  simp only [Bank,Header.bind_iff,bankOperation_iff,pure,Except.pure,Except.ok.injEq]
  simp only [eq_comm]

theorem Imported.read (h : Imported s ws op) : resolveOp p s ws = .ok op := by
  obtain ⟨cmd,⟨lib,verb,args,rfl,prim⟩,visible,out⟩ := h
  exact (Protocol.resolve_iff lib).mpr ⟨cmd,⟨lib,verb,args,rfl,prim⟩,visible,out⟩

theorem Bank.tagged (h : Bank s ws op) : ∃ k args, ws = k::args ∧ k ∈ banks := by
  obtain ⟨_,sel,_⟩ := h
  cases sel <;> exact ⟨_,_,rfl,by decide⟩

theorem Bank.read (h : Bank s ws op) : resolveOp p s ws = .ok op := by
  obtain ⟨k,args,rfl,t⟩ := h.tagged
  have bypass : ∀ k ∈ banks, SystemOp.Plain k := by unfold SystemOp.Plain; decide
  have skip := bypass k t
  have hit : ["save","restore","copy","views","cleanup"].contains k := List.contains_iff_mem.mpr t
  cases args <;> simp only [resolveOp,skip.integer,skip.lane,skip.float,skip.dot,hit,Bool.false_and,
    Bool.false_eq_true,↓reduceIte,List.headD_cons,pure_bind] <;> exact (bank_iff _).mpr h

end ViveProofs.CoreSyntax.StorageOp.Resolver
