-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.SystemOp.Meaning

/-! Operand resolution implies the stated lexical role whenever
    the registered names used by the instruction are identifiers. -/
namespace ViveProofs.CoreSyntax.SystemOp
open Vive.Core
open Check (OperandScope resolveOp)
open Header (Name)

def Declared (d : Proc) (w : String) := w ∈ names d → Name w

def Command.named (d : Proc) (cmd : Command) := ∀ v ∈ cmd.fields, Declared d v.2

private theorem bank (spell : Declared d w) (hit : Index (names d) w i) : Name w := by
  obtain ⟨bound,eq,_⟩ := hit
  apply spell
  rw [←eq]
  exact List.getElem_mem ..

private theorem slot (spell : Declared d w) (hit : Place (OperandScope.ofProc d) w i) : Name w :=
  bank spell ((place_iff d).mp hit)

private theorem value (spell : Declared d w) (v : Word (OperandScope.ofProc d) w a) : Role.value.accepts w := by
  cases v with
  | literal num => exact .inr ⟨_,num⟩
  | register _ t => exact .inl (slot spell t.1)

private theorem decimal (spell : Declared d w) (v : Argument (names d) w a) : Role.decimal.accepts w := by
  cases v with
  | literal digits fits => exact .inr ⟨_,digits,fits⟩
  | place _ found => exact .inl (bank spell found)

theorem valid_of_meaning (cmd : Command) (names_ : cmd.named d) (read : Meaning (OperandScope.ofProc d) cmd op) : cmd.valid := by
  cases cmd <;> simp only [Command.named,Command.valid,Command.fields,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at names_ ⊢
  case set | ctz | alloc | grow =>
    obtain ⟨_,_,dst,x,_⟩ := read
    exact ⟨slot names_.1 dst.1,value names_.2 x⟩
  case binary | store =>
    obtain ⟨_,_,_,dst,x,y,_⟩ := read
    exact ⟨slot names_.1 dst.1,value names_.2.1 x,value names_.2.2 y⟩
  case cmp =>
    obtain ⟨_,_,x,y,_⟩ := read
    exact ⟨value names_.1 x,value names_.2 y⟩
  case load =>
    obtain ⟨_,_,_,dst,src,i,_⟩ := read
    exact ⟨slot names_.1 dst.1,slot names_.2.1 src.1,value names_.2.2 i⟩
  case move =>
    obtain ⟨_,_,src,dst,_⟩ := read
    exact ⟨slot names_.1 src,slot names_.2 dst⟩
  case release =>
    obtain ⟨_,src,_⟩ := read
    exact slot names_ src.1
  case clear =>
    obtain ⟨_,src,_⟩ := read
    exact slot names_ src
  case copy =>
    obtain ⟨_,_,_,_,_,dst,i,src,j,n,_⟩ := read
    obtain ⟨a,b,c,e,f⟩ := names_
    exact ⟨bank a dst,decimal b i,bank c src,decimal e j,decimal f n⟩
  case save =>
    obtain ⟨_,_,dst,x,_⟩ := read
    exact ⟨bank names_.1 dst,decimal names_.2 x⟩
  case restore =>
    obtain ⟨_,_,dst,src,_⟩ := read
    exact ⟨bank names_.1 dst,bank names_.2 src⟩

theorem valid (cmd : Command) (names_ : cmd.named d) (read : resolveOp p (OperandScope.ofProc d) cmd.words = .ok op) :
    cmd.valid := valid_of_meaning cmd names_ ((resolve_iff cmd).mp read)

end ViveProofs.CoreSyntax.SystemOp
