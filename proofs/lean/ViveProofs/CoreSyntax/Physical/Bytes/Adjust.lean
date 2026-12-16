-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Bytes.Extent

/-! A set substitutes only its source operand. A call substitutes
    actuals before the first successor, preserving the callee and
    continuation words. Storage places and views keep their names. -/
namespace ViveProofs.CoreSyntax.Physical.Bytes
open Vive.Core (ByteFields)
open Types (Each each_iff)
open Header (bind_iff)

def actual (arg : String) := arg != "?" && arg != "else" && arg != "->"

def CallTerm (ls : List ByteFields) (record : String → ByteFields.Receiver) (item : String × String) (out : String) :=
  if item.2 = "=>" then item.1 = out else Extent ls record item.1 out

def CallTerms (ls : List ByteFields) (record : String → ByteFields.Receiver) (args out : List String) :=
  Each (CallTerm ls record) (args.zip ("" :: args)) out

theorem terms_iff : ByteFields.callExtents ls record args = .ok out ↔ CallTerms ls record args out := by
  have term (pair : String × String) (y : String) :
      (if pair.2 == "=>" then .ok pair.1 else ByteFields.extentWord ls record pair.1) = .ok y ↔
        CallTerm ls record pair y := by
    by_cases h : pair.2 = "=>" <;> simp [CallTerm,h,extent_iff]
  unfold ByteFields.callExtents CallTerms
  rw [each_iff]
  exact ⟨fun h => h.imp fun x _ y e => (term x y).mp e, fun h => h.imp fun x _ y e => (term x y).mpr e⟩

def CallInputs (ls : List ByteFields) (record : String → ByteFields.Receiver) (args out : List String) :=
  match args with
  | [] => [] = out
  | f :: ws => ∃ xs, CallTerms ls record (ws.takeWhile actual) xs ∧ f :: (xs ++ ws.dropWhile actual) = out

def Operand (ls : List ByteFields) (record : String → ByteFields.Receiver)
    (roles : Array Vive.Source.StorageOp.Role) (item : String × Nat) (out : String) :=
  if roles[item.2]? matches some .place | some .view then item.1 = out
  else Extent ls (fun n => match record n with
    | .record => if ls.any (·.name == n) then .layout else .slot
    | kind => kind) item.1 out

private theorem operand_iff :
    ByteFields.extentOperand ls record roles x = .ok y ↔ Operand ls record roles x y := by
  unfold ByteFields.extentOperand Operand
  cases roles[x.2]? with
  | none => exact extent_iff
  | some role =>
    cases role <;> first | exact extent_iff | simp

private theorem indexed_iff {xs : List (String × Nat)} :
    xs.mapM (ByteFields.extentOperand ls record roles) = .ok ys ↔ Each (Operand ls record roles) xs ys := by
  rw [each_iff]
  exact ⟨fun h => h.imp fun _ _ _ e => operand_iff.mp e, fun h => h.imp fun _ _ _ e => operand_iff.mpr e⟩

def Adjust (ls : List ByteFields) (record : String → ByteFields.Receiver) (cmd : String) (args out : List String) :=
  if Vive.Source.Call.direct cmd then CallInputs ls record args out else
    match cmd,args with
    | "set", [dst,src] => ∃ x, Extent ls record src x ∧ [dst,x] = out
    | _,_ => Each (Operand ls record (Vive.Source.StorageOp.operandRoles cmd (args.takeWhile actual).length))
        args.zipIdx out

theorem extents_iff {xs : List String} :
    xs.mapM (ByteFields.extentWord ls record) = .ok ys ↔ Each (Extent ls record) xs ys := by
  rw [each_iff]
  exact ⟨fun h => h.imp fun _ _ _ e => extent e,fun h => h.imp fun _ _ _ e => e.read⟩

theorem adjust_iff : ByteFields.extentArgs ls record cmd args = .ok out ↔ Adjust ls record cmd args out := by
  unfold ByteFields.extentArgs Adjust
  dsimp only
  split
  · cases args <;> simp [CallInputs,span_eq,bind_iff,terms_iff,actual,pure,Except.pure] <;> rfl
  · split <;> simp_all [bind_iff,extent_iff,indexed_iff,pure,Except.pure] <;> rfl

def Needed (args : List String) := ∃ arg ∈ args, Ending arg

theorem needed_iff {args : List String} : args.any ByteFields.isExtent ↔ Needed args := by
  simp [Needed,ending_iff]

end ViveProofs.CoreSyntax.Physical.Bytes
