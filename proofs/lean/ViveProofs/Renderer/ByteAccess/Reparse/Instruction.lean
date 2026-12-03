-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ByteAccess.Reparse.Evidence

/-! Universal C readback for the actual u8 instruction emitter,
    including the assignment operands and transfer guards. -/
namespace ViveProofs.Renderer.ByteAccess.Reparse
open Vive.C.Scalar (Token Tokens Expr Place)
open Renderer.Operands (Valid ObjectCode WordCode)

open Vive.C.Views (Transfer)
open Vive.C.Scalar.Parser (parsePlace)
open Vive.Core
open Native (Emitter GuardedAccess)
open Native.ScalarC (homes)
open Native.ByteAccess (Index)
open Renderer.Statement (plain)

/-- The transfer's expressions come from the original instruction's
    selected homes, including the possibly indirect descriptor. -/
def ReadHome (e : Emitter) (dst src : Nat) (i : Index) (yes no : Nat) (t : Transfer) :=
  ∃ spelling view pos out, e.contents src = .ok spelling ∧ parsePlace spelling = some view ∧
    (homes e).arg i.original = some pos ∧ (homes e).place dst = some out ∧
    t = expected ⟨view,pos,.load out⟩ (readChecks i.bounds) yes no

def WriteHome (e : Emitter) (dst : Nat) (i : Index) (arg : Arg) (fits : Bool) (yes no : Nat) (t : Transfer) :=
  ∃ view pos val, (homes e).place dst = some view ∧ (homes e).arg i.original = some pos ∧
    (homes e).arg arg = some val ∧ t = expected ⟨view,pos,.store val⟩ (writeChecks i.bounds fits) yes no

variable {e : Emitter} {gate : Option (GuardedAccess e.proc e.elisions.descriptors)}

theorem read_at (issued : Native.Instructions.emitOp e plans pc (.byteLoad dst src idx .u8) yes no body gate fp win = .ok stmt)
    (original : (index e pc (.byteLoad dst src idx .u8) idx body gate).expression = e.arg idx) :
    ∃ t, Recognized (plain uses stmt) t ∧ ReadHome e dst src (index e pc (.byteLoad dst src idx .u8) idx body gate) yes no t := by
  let i := index e pc (.byteLoad dst src idx .u8) idx body gate
  obtain ⟨name,owner_,source⟩ := read_instruction (uses := uses) issued
  change e.contents src = .ok name at owner_
  obtain ⟨_,view,addr⟩ := Operands.contents owner_
  obtain ⟨_,pos,position,idx_⟩ := Operands.arg_present e idx
  obtain ⟨_,target,place,parsed⟩ := Operands.place_present e dst
  let op : Transfer.Operands := ⟨view,pos,.load target⟩
  let operands : Names := {view := name,pos := e.arg idx,dst := e.place dst}
  let checks := readChecks i.bounds
  have spelled : Spelled operands op := ⟨⟨_,addr⟩,⟨_,position⟩,⟨_,place⟩⟩
  have ready : WellFormed op checks := ⟨flag_ok,by intro bad; contradiction⟩
  rw [byte_plan,original] at source
  refine ⟨expected op checks yes no,?_,name,view,pos,target,owner_,addr.parse,idx_,parsed,rfl⟩
  change plain uses stmt = direct operands .load (need i.bounds) yes no at source
  rw [source,←guards_read i.bounds]
  exact spelled.recognized ready yes no

theorem write_at (issued : Native.Instructions.emitOp e plans pc (.byteStore dst idx arg .u8) yes no body gate fp win = .ok stmt)
    (original : (index e pc (.byteStore dst idx arg .u8) idx body gate).expression = e.arg idx) :
    ∃ t, Recognized (plain uses stmt) t ∧ WriteHome e dst (index e pc (.byteStore dst idx arg .u8) idx body gate)
      arg (e.storedWords.admits pc arg .u8) yes no t := by
  let i := index e pc (.byteStore dst idx arg .u8) idx body gate
  let fits := e.storedWords.admits pc arg .u8
  have source := write_instruction (uses := uses) issued
  obtain ⟨_,view,place,parsed⟩ := Operands.place_present e dst
  obtain ⟨_,pos,position,idx_⟩ := Operands.arg_present e idx
  obtain ⟨_,val,word,found⟩ := Operands.arg_present e arg
  let op : Transfer.Operands := ⟨view,pos,.store val⟩
  let operands : Names := {view := e.place dst,pos := e.arg idx,value := e.arg arg}
  let checks := writeChecks i.bounds fits
  have spelled : Spelled operands op := ⟨⟨_,place⟩,⟨_,position⟩,⟨_,word⟩⟩
  have ready : WellFormed op checks := ⟨flag_ok,fun _ => ⟨val,rfl⟩⟩
  dsimp only at source
  rw [original] at source
  refine ⟨expected op checks yes no,?_,view,pos,val,parsed,idx_,found,rfl⟩
  change plain uses stmt = direct operands .store (need i.bounds ++ byte fits) yes no at source
  rw [source,←guards_write i.bounds fits]
  exact spelled.recognized ready yes no

/-- Any successful generic u8 emission without a replaced loop
    cursor reparses exactly, independently of its runtime inputs. -/
theorem read (issued : Native.Instructions.emitOp e plans pc (.byteLoad dst src idx .u8) yes no body none fp win = .ok stmt) :
    ∃ t, Recognized (plain uses stmt) t ∧ ReadHome e dst src (index e pc (.byteLoad dst src idx .u8) idx body none) yes no t :=
  read_at issued (expression ..)

theorem write (issued : Native.Instructions.emitOp e plans pc (.byteStore dst idx arg .u8) yes no body none fp win = .ok stmt) :
    ∃ t, Recognized (plain uses stmt) t ∧ WriteHome e dst (index e pc (.byteStore dst idx arg .u8) idx body none)
      arg (e.storedWords.admits pc arg .u8) yes no t :=
  write_at issued (expression ..)

end ViveProofs.Renderer.ByteAccess.Reparse
