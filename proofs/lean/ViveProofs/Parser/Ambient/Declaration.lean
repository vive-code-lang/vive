-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Syntax.RawProc
import Vive.Source.Signature.Render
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

def inputs (tys : List Ty) := tys.zipIdx.map fun (t,i) =>
  Vive.Source.Field.slot {name := s!"x{i}",type := some t.spelling,live := true}

def results (op : AmbientOp) (tys : List Ty) :=
  (op.outputNames.zip tys).map fun (n,t) => Vive.Source.Field.slot {name := n,type := some t.spelling,live := false}

def Frame (op : AmbientOp) (f : Vive.Source.Signature) :=
  ∃ a b, op.inputs = .ok a ∧ op.outputs = .ok b ∧
    {entry := inputs a ++ results op b,ok := ⟨true,op.outputNames⟩,err := ⟨true,[]⟩} = f

theorem signature_iff : signature op = .ok sig ↔ Frame op sig := by
  simp [signature,Frame,inputs,results,bind_iff,result_pure,result_map,
    and_assoc,exists_and_left]

def written (f : Vive.Source.Signature) :=
  let slots := f.entry.map fun | .slot s => s.render | m => m.entryToken
  let mask := fun (e : Vive.Source.Exit) => if e.inheritEntry then "=" :: e.fields else e.fields
  ["in"] ++ slots ++ ["ok"] ++ mask f.ok ++ ["err"] ++ mask f.err

theorem Frame.spelling (h : Frame op f) : Signature op (written f) := by
  obtain ⟨a,b,ins,outs,rfl⟩ := h
  refine ⟨a,b,ins,outs,?_⟩
  have render (n ty : String) (live : Bool) :
      ({name := n,type := some ty,live} : Vive.Source.Formal).render =
        (if live then n else n ++ "?") ++ ":" ++ ty := rfl
  have string (x : String) : toString x = x := rfl
  simp [written,inputPlaces,resultPlaces,inputs,results,List.map_map,Function.comp_def,render,string,String.append_assoc]

theorem Signature.places (s : Signature op sig) :
    ∃ args results, op.inputs = .ok args ∧ op.outputs = .ok results ∧
      (inputPlaces args).length = args.length ∧ (resultPlaces op results).length = results.length ∧
      sig.length = args.length + 2 * results.length + 5 := by
  obtain ⟨args,results,ins,outs,rfl⟩ := s
  have eq := output_count outs
  refine ⟨args,results,ins,outs,?_⟩
  simp [resultPlaces,inputPlaces,eq,List.length_zip]
  omega

def leaf (header : Line) (name : String) (op : AmbientOp) (sig : Vive.Source.Signature) : RawProc :=
  {header,name,isPrivate := true,worker := .foreign ⟨⟨name,sig,false⟩,.ambient op,.localCall,none,none,none⟩}

def Declared (header : Line) (name instruction : String) (words : List String) (out : RawProc) :=
  ∃ op sig, Operation instruction words op ∧ Symbol name ∧ Frame op sig ∧ leaf header name op sig = out

theorem declared_iff :
    RawProc.ambient header name inst words = .ok out ↔ Declared header name inst words out := by
  simp [RawProc.ambient,RawProc.native,Declared,leaf,bind_iff,result_map,result_pure,declaration_iff,operation_iff,
    signature_iff,and_assoc,exists_and_left]

theorem Declared.located (d : Declared header name inst words out) :
    out.header = header ∧ out.name = name ∧ out.isPrivate = true ∧ out.body = #[] ∧
      ∃ op b, Operation inst words op ∧ out.worker = .foreign b ∧
        Frame op b.procedure.frame ∧ b.target = .ambient op := by
  obtain ⟨op,_,h,_,s,rfl⟩ := d
  exact ⟨rfl,rfl,rfl,rfl,op,_,h,rfl,s,rfl⟩

end ViveProofs.Parser.Ambient
