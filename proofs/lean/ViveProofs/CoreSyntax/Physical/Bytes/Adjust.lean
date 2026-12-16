-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Bytes.Extent

/-! A set substitutes only its source operand. A call substitutes
    actuals before the first successor, preserving the callee and
    continuation words. Bound places retain their spelling in every operation. -/
namespace ViveProofs.CoreSyntax.Physical.Bytes
open Vive.Core (ByteFields)
open Types (Each each_iff)
open Header (bind_iff)

def actual (arg : String) := arg != "?" && arg != "else" && arg != "->"

def CallInputs (ls : List ByteFields) (record : String → Bool) (args out : List String) :=
  match args with
  | [] => [] = out
  | f :: ws => ∃ xs, Each (Extent ls record) (ws.takeWhile actual) xs ∧ f :: (xs ++ ws.dropWhile actual) = out

def Adjust (ls : List ByteFields) (record : String → Bool) (cmd : String) (args out : List String) :=
  if Vive.Source.Call.direct cmd || Vive.Source.Targets.storageHandler cmd then CallInputs ls record args out else
    match cmd,args with
    | "field", _ => args = out
    | "set", [dst,src] => ∃ x, Extent ls record src x ∧ [dst,x] = out
    | _,_ => Each (Extent ls record) args out

theorem extents_iff {xs : List String} :
    xs.mapM (ByteFields.extentWord ls record) = .ok ys ↔ Each (Extent ls record) xs ys := by
  rw [each_iff]
  exact ⟨fun h => h.imp fun _ _ _ e => extent e,fun h => h.imp fun _ _ _ e => e.read⟩

theorem adjust_iff : ByteFields.extentArgs ls record cmd args = .ok out ↔ Adjust ls record cmd args out := by
  unfold ByteFields.extentArgs Adjust
  dsimp only
  split
  · cases args <;> simp [CallInputs,span_eq,bind_iff,extents_iff,actual,pure,Except.pure] <;> rfl
  · split <;> simp_all [bind_iff,extent_iff,extents_iff,pure,Except.pure]

def Needed (args : List String) := ∃ arg ∈ args, Ending arg

theorem needed_iff {args : List String} : args.any ByteFields.isExtent ↔ Needed args := by
  simp [Needed,ending_iff]

end ViveProofs.CoreSyntax.Physical.Bytes
