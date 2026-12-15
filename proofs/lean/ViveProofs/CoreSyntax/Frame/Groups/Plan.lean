-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Groups.Result
import ViveProofs.CoreSyntax.Frame.Groups.Access

/-! Full expansion of the source signature. The plan records the
    caller file, grouped input fields, explicit live result tokens
    on each exit and reindexed read-only requirements. -/
namespace ViveProofs.CoreSyntax.Schemas.Groups
open Vive.Source (Field Formal Signature Procedure Exit)
open Vive.FrameSyntax (Frame)
open Vive.Frontend.Layouts (Layout)
open Vive.Frontend.Layouts (groups grouped)
open Header (bind_iff)

def Uses (s : Signature) :=
  (∃ w, Field.group w ∈ s.entry) ∨ ∃ w ∈ s.ok.fields ++ s.err.fields, marked '%' w

theorem grouped_iff : grouped s ↔ Uses s := by
  have mark (w : String) : Vive.Source.hasMarker w '%' ↔ marked '%' w := marked_iff
  simp only [grouped,Vive.Source.Signature.hasGroups,←List.any_append,Uses,Bool.or_eq_true,List.any_eq_true,mark]
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨f,m,h⟩
    cases f <;> cases h
    exact ⟨_,m⟩
  · rintro ⟨w,m⟩; exact ⟨_,m,rfl⟩

def caller (path : String) (parts : List Piece) : Layout :=
  ⟨path,parts.filterMap Prod.fst,parts.flatMap Prod.snd⟩

def finish (p : Procedure) (entry : List Field) (ok err : Exit) :=
  {p with frame := {p.frame with entry,ok,err}}

def Plan (fs : List Frame) (path : String) (p q : Procedure) (ns : Option String) :=
  ∃ parts, Layouts.Matches (Item fs ns) p.frame.entry parts ∧
    let who := caller path parts
    ns = some path ∧ q.frame.entry = who.entry ∧
      Output fs who ns p.frame.ok q.frame.ok ∧ Output fs who ns p.frame.err q.frame.err ∧
      q = finish p q.frame.entry q.frame.ok q.frame.err

def Expansion (fs : List Frame) (path : String) (p q : Procedure) (ns : Option String) :=
  (¬Uses p.frame ∧ q = p ∧ ns = none) ∨ (Uses p.frame ∧ Plan fs path p q ns)

private theorem reuse (f : Exit → Except String Exit) (k : Exit → Exit → Except String α) :
    (f a >>= fun x => (if a = b then pure x else f b) >>= k x) =
    (f a >>= fun x => f b >>= k x) := by
  split
  · subst b; cases f a <;> rfl
  · rfl

private theorem planned (schemas : Collection ms fs) (use_ : grouped p.frame) :
    groups fs path p = .ok (q,ns) ↔ Plan fs path p q ns := by
  simp only [groups,use_,if_true,pure_bind,reuse]
  simp only [bind_iff,input_iff schemas,result_iff schemas,
    pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨parts,shape,yes,y,no,n,rfl,rfl⟩
    exact ⟨parts,shape,rfl,rfl,y,n,rfl⟩
  · rintro ⟨parts,shape,rfl,head,y,n,rest⟩
    refine ⟨parts,shape,q.frame.ok,y,q.frame.err,n,?_,rfl⟩
    rw [head] at rest
    exact rest.symm

theorem groups_iff (schemas : Collection ms fs) : groups fs path p = .ok (q,ns) ↔ Expansion fs path p q ns := by
  unfold Expansion
  by_cases group : grouped p.frame
  · simp only [planned schemas group,grouped_iff.mp group,not_true_eq_false,false_and,false_or,true_and]
  · have no : ¬Uses p.frame := fun x => group (grouped_iff.mpr x)
    simp [groups,group,no,pure,Except.pure,eq_comm]

/-- A named exit refers to a complete, contiguous group in the typed entry.
    Its entry state can differ from the one requested on exit. -/
theorem Plan.whole (c : Collection ms fs) (plan : Plan fs path p q ns)
    (mem : token ∈ p.frame.ok.fields ++ p.frame.err.fields) (exit : Chosen fs token out) :
    ∃ w u, Field.group w ∈ p.frame.entry ∧ Chosen fs w u ∧ u.frame = out.frame ∧
      List.IsInfix (fields ns u) q.frame.entry := by
  obtain ⟨parts,shape,_,row,⟨_,yes,_⟩,⟨_,no,_⟩,_⟩ := plan
  have has := (List.mem_append.mp mem).elim
    (fun m => exit_contains c yes m exit) (fun m => exit_contains c no m exit)
  obtain ⟨f,seen,name⟩ := has
  obtain ⟨piece,pm,key⟩ := List.mem_filterMap.mp seen
  obtain ⟨item,im,rule⟩ := shape.member pm
  cases item with
  | slot _ | capability _ => cases rule; cases key
  | group w =>
    rcases rule with ⟨u,sel,rfl⟩ | ⟨_,_,rfl⟩
    · cases Option.some.inj key
      obtain ⟨_,_,present,_⟩ := exit
      obtain ⟨state,ref,entered,live⟩ := sel
      have found := (find_frame c).mpr ⟨entered,name⟩
      have named := (find_frame c).mpr ⟨present,rfl⟩
      refine ⟨w,u,im,⟨state,ref,entered,live⟩,Option.some.inj (found.symm.trans named),?_⟩
      rw [row]
      obtain ⟨pre,post,rfl⟩ := List.append_of_mem pm
      exact ⟨pre.flatMap Prod.snd,post.flatMap Prod.snd,by simp [caller,List.flatMap_append]⟩
    · cases key

theorem Expansion.origins (h : Expansion fs path p q ns) (mem : field ∈ q.frame.entry) :
    field ∈ p.frame.entry ∨ Expanded fs ns p.frame.entry field := by
  rcases h with ⟨_,rfl,_⟩ | ⟨_,_,shape,_,eq,_⟩
  · exact .inl mem
  · exact (Entry.of_parts shape eq).origin mem

theorem Expansion.requirement {k i : Nat} (h : Expansion fs path p q ns) (at_ : p.frame.requiredReadOnly[k]? = some i)
    (ref : p.frame.formals[i]? = some x) :
    ∃ j : Nat, q.frame.requiredReadOnly[k]? = some j ∧ q.frame.formals[j]? = some x := by
  rcases h with ⟨_,rfl,_⟩ | ⟨_,_,shape,_,eq,_⟩
  · exact ⟨_,at_,ref⟩
  · exact Groups.requirement (Entry.of_parts shape eq) at_ ref

theorem Expansion.keeps (h : Expansion fs path p q ns) (y : f ∈ p.frame.formals) : f ∈ q.frame.formals := by
  rcases h with ⟨_,rfl,_⟩ | ⟨_,_,shape,_,eq,_⟩
  · exact y
  · exact (Entry.of_parts shape eq).formal y

end ViveProofs.CoreSyntax.Schemas.Groups
