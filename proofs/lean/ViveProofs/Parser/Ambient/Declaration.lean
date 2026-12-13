-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Syntax.RawProc
import ViveProofs.CoreSyntax.Header.Symbols
import ViveProofs.Parser.Ambient.Instruction

/-! Private ambient declarations attach one selected native leaf.
    The signature numbers its typed inputs, allocates one vacant
    position per result and completes those positions on success. -/
namespace ViveProofs.Parser.Ambient
open Vive.Core (AmbientOp Ty Line)
open Vive.Core.Syntax (RawProc)
open Vive.Source.Ambient (signature)
open CoreSyntax.Header (Symbol declaration_iff bind_iff)
open CoreSyntax.Types (Each each_iff)

private theorem count {r : α → β → Prop} (h : Each r xs ys) : ys.length = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem output_count (h : AmbientOp.outputs op = .ok tys) : tys.length = op.outputNames.length := by
  cases op <;> simp only [AmbientOp.outputs,bind_iff,result_map,result_pure,Except.ok.injEq,each_iff] at h
  all_goals first | subst tys; rfl | obtain ⟨_,_,rfl⟩ := h; rfl | simpa [AmbientOp.outputNames] using count h

def inputPlaces (tys : List Ty) := tys.zipIdx.map fun (t,i) => s!"x{i}:{t.spelling}"
def resultPlaces (op : AmbientOp) (tys : List Ty) :=
  (op.outputNames.zip tys).map fun (name,ty) => name ++ "?:" ++ ty.spelling

def Signature (op : AmbientOp) (sig : List String) :=
  ∃ args results, op.inputs = .ok args ∧ op.outputs = .ok results ∧
    ["in"] ++ (inputPlaces args ++ resultPlaces op results) ++ ["ok","="] ++ op.outputNames ++ ["err","="] = sig

theorem signature_iff : signature op = .ok sig ↔ Signature op sig := by
  simp [signature,AmbientOp.signature,Signature,inputPlaces,resultPlaces,bind_iff,result_pure,result_map,
    and_assoc,exists_and_left]

theorem Signature.places (s : Signature op sig) :
    ∃ args results, op.inputs = .ok args ∧ op.outputs = .ok results ∧
      (inputPlaces args).length = args.length ∧ (resultPlaces op results).length = results.length ∧
      sig.length = args.length + 2 * results.length + 5 := by
  obtain ⟨args,results,ins,outs,rfl⟩ := s
  have eq := output_count outs
  refine ⟨args,results,ins,outs,?_⟩
  simp [resultPlaces,inputPlaces,eq,List.length_zip]
  omega

def leaf (header : Line) (name : String) (op : AmbientOp) (sig : List String) : RawProc :=
  { header,name,sig,isPrivate := true,nativeLeaf := some (.ambient op) }

def Declared (header : Line) (name instruction : String) (words : List String) (out : RawProc) :=
  ∃ op sig, Operation instruction words op ∧ Symbol name ∧ Signature op sig ∧ leaf header name op sig = out

theorem declared_iff :
    RawProc.ambient header name inst words = .ok out ↔ Declared header name inst words out := by
  simp [RawProc.ambient,Declared,leaf,bind_iff,result_map,result_pure,declaration_iff,operation_iff,
    signature_iff,and_assoc,exists_and_left]

theorem Declared.located (d : Declared header name inst words out) :
    out.header = header ∧ out.name = name ∧ out.isPrivate = true ∧ out.body = #[] ∧
      ∃ op, Operation inst words op ∧ Signature op out.sig ∧ out.nativeLeaf = some (.ambient op) := by
  obtain ⟨op,_,h,_,s,rfl⟩ := d
  exact ⟨rfl,rfl,rfl,rfl,op,h,s,rfl⟩

end ViveProofs.Parser.Ambient
