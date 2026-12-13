-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Groups.Result
import ViveProofs.CoreSyntax.Frame.Groups.Access

/-! Full expansion of the source signature. The plan records the
    lookup names, grouped input fields, explicit live result tokens
    on each exit and reindexed read-only requirements. -/
namespace ViveProofs.CoreSyntax.Schemas.Groups
open Vive.Source (Field Formal Signature Procedure Exit)
open Vive.FrameSyntax (Frame)
open Vive.FrameCalls (Proc)
open Vive.Frontend.Layouts (groups grouped groupNames MemberNames)
open Header (bind_iff)

def Uses (s : Signature) :=
  (∃ w, Field.group w ∈ s.entry) ∨ ∃ w ∈ s.ok.fields ++ s.err.fields, marked '%' w

theorem grouped_iff : grouped s ↔ Uses s := by
  have mark (w : String) : w.startsWith "%" ↔ marked '%' w := marked_iff
  simp only [grouped,Text.isPrefixOf_eq,←List.any_append,Uses,Bool.or_eq_true,List.any_eq_true,mark]
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨f,m,h⟩
    cases f <;> cases h
    exact ⟨_,m⟩
  · rintro ⟨w,m⟩; exact ⟨_,m,rfl⟩

def caller (path : String) (p : Procedure) (layout : List Vive.FrameCalls.Slot) : Proc := ⟨p.name,path,false,layout⟩

def bindings (fs : List Frame) (who : Proc) := who.slots.map (fun s => (s.name,internal fs who s))

def finish (p : Procedure) (entry : List Field) (ok err : Exit) :=
  {p with frame := {p.frame with entry,ok,err}}

def Plan (fs : List Frame) (path : String) (p q : Procedure) (ns : MemberNames) :=
  ∃ layout, Input fs (p.frame.entry.map Field.entryToken) layout ∧
    let who := caller path p layout
    ns = bindings fs who ∧ Entry fs ns p.frame.entry q.frame.entry ∧
      Output fs who ns p.frame.ok q.frame.ok ∧ Output fs who ns p.frame.err q.frame.err ∧
      q = finish p q.frame.entry q.frame.ok q.frame.err

def Expansion (fs : List Frame) (path : String) (p q : Procedure) (ns : MemberNames) :=
  (¬Uses p.frame ∧ q = p ∧ ns = []) ∨ (Uses p.frame ∧ Plan fs path p q ns)

private theorem planned (schemas : Collection ms fs) (use_ : grouped p.frame) :
    groups fs path p = .ok (q,ns) ↔ Plan fs path p q ns := by
  simp only [groups,use_,if_true,pure_bind]
  simp only [bind_iff,entry_iff schemas,input_iff schemas,result_iff schemas,
    pure,Except.pure,Except.ok.injEq,Prod.mk.injEq,table]
  constructor
  · rintro ⟨layout,shape,args,head,yes,y,no,n,rfl,rfl⟩
    exact ⟨layout,shape,rfl,head,y,n,rfl⟩
  · rintro ⟨layout,shape,names,head,y,n,rest⟩
    subst ns
    exact ⟨layout,shape,q.frame.entry,head,q.frame.ok,y,q.frame.err,n,rest.symm,rfl⟩

theorem groups_iff (schemas : Collection ms fs) : groups fs path p = .ok (q,ns) ↔ Expansion fs path p q ns := by
  unfold Expansion
  by_cases group : grouped p.frame
  · simp only [planned schemas group,grouped_iff.mp group,not_true_eq_false,false_and,false_or,true_and]
  · have no : ¬Uses p.frame := fun x => group (grouped_iff.mpr x)
    simp [groups,group,no,pure,Except.pure,eq_comm]

theorem Expansion.origins (h : Expansion fs path p q ns) (mem : field ∈ q.frame.entry) :
    field ∈ p.frame.entry ∨ Expanded fs ns p.frame.entry field := by
  rcases h with ⟨_,rfl,_⟩ | ⟨_,_,_,_,entry,_⟩
  · exact .inl mem
  · exact entry.origin mem

theorem Expansion.requirement {k i : Nat} (h : Expansion fs path p q ns) (at_ : p.frame.requiredReadOnly[k]? = some i)
    (ref : p.frame.formals[i]? = some x) :
    ∃ j : Nat, q.frame.requiredReadOnly[k]? = some j ∧ q.frame.formals[j]? = some x := by
  rcases h with ⟨_,rfl,_⟩ | ⟨_,_,_,_,e,_⟩
  · exact ⟨_,at_,ref⟩
  · exact Groups.requirement e at_ ref

theorem Expansion.keeps (h : Expansion fs path p q ns) (y : f ∈ p.frame.formals) : f ∈ q.frame.formals := by
  rcases h with ⟨_,rfl,_⟩ | ⟨_,_,_,_,e,_⟩
  · exact y
  · exact e.formal y

end ViveProofs.CoreSyntax.Schemas.Groups
