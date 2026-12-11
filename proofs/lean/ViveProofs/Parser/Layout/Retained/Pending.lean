-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Retained.Dispatch

/-! A mixed module's syntax is stored by the exact site of its
    declaration. Selection reaches either that declaration or a
    generated helper retaining the same body. -/
namespace ViveProofs.Parser.Layout.Retained
open Vive.Compiler.Correspondence
open Vive.Core (declaredProc)
open Vive.Core.Result (bind_ok)
open Vive.Surface.Frame (Pending)

def site (d : Vive.Source.Declaration) := (d.header.number,d.header.column)

structure Installed (unit : Pending) (owner : Frame.Source) : Prop where
  present : owner.declaration ∈ unit.unit.declarations.toList
  file : owner.declaration.header.file = unit.unit.file
  lookup : unit.bodies[site owner.declaration]? = some owner.body
  original : owner.enclosing = none
  plain : owner.slice? = none
  signature : ∃ d sig, owner.declaration.procedure = some d ∧ declaredProc d.name = .ok sig ∧
    owner.params = sig.params ∧ (Flat d.frame → owner.signature = d.frame)

private def Raw (unit : Pending) (owner : Frame.Source) :=
  Installed unit owner ∧ ∀ d, owner.declaration.procedure = some d → owner.signature = d.frame

private theorem install (h : Raw unit source) (k : Bound source owner) : Installed unit owner := by
  obtain ⟨⟨mem,file,stored,orig,plain,d,sig,proc,ref,args,_⟩,exact_⟩ := h
  refine ⟨by rw [k.decl]; exact mem, by rw [k.decl,file], by rw [k.decl,k.body]; exact stored, k.enclosing.trans orig,
    k.slice.trans plain,d,sig,by rw [k.decl]; exact proc,ref,k.params.trans args,?_⟩
  intro flat
  have eq := exact_ d proc
  rw [←eq] at flat
  exact (k.signature flat).trans eq

def Named (owner : Frame.Source) (proc : String) :=
  ∃ d sig, owner.declaration.procedure = some d ∧ declaredProc d.name = .ok sig ∧ owner.resolve sig.name = some proc

def Registered (unit : Pending) (file proc : String) (worker : Frame.Source) :=
  ∃ owner, Installed unit owner ∧
    ((bare worker = owner ∧ Named owner proc) ∨ Helper file proc owner (bare worker))

theorem Registered.source (h : Registered unit file proc s) :
    ∃ d ∈ unit.unit.declarations.toList, unit.bodies[site d]? = some s.body ∧
      (s.enclosing.map Prod.fst).getD s.declaration = d := by
  rcases h with ⟨owner,installed,⟨same,name⟩ | helper⟩
  · subst owner
    have original : s.enclosing = none := installed.original
    exact ⟨s.declaration,installed.present,installed.lookup,by simp [original]⟩
  · obtain ⟨body,enclosing,_⟩ := helper.body
    change s.enclosing = _ at enclosing
    change s.body = _ at body
    exact ⟨owner.declaration,installed.present,by rw [body]; exact installed.lookup,by simp [enclosing]⟩

theorem registered (ok : (frameSource schemas env (FrameEntries.of unit) file types resolve).read target = .ok (some (.framed s))) :
    Registered unit file target.name s := by
  unfold frameSource at ok
  obtain ⟨sig,raw,parent,mem,made,related⟩ := choose_origin ok
  simp only [FrameEntries.of,Array.toList_filterMap,List.mem_filterMap] at mem
  obtain ⟨decl,present,entry⟩ := mem
  obtain ⟨p,proc_,entry⟩ := Option.bind_eq_some.mp entry
  split at entry
  · cases entry
  · rename_i foundSig declared
    obtain ⟨body,stored,entry⟩ := Option.bind_eq_some.mp entry
    cases entry
    unfold Pending.body? at stored
    split at stored <;> try contradiction
    rename_i sameFile
    let src : Frame.Source := {
      signature := p.frame,body,types,resolve,params := sig.params,
      inst := familyTypes sig target,declaration := decl,environment := env}
    have valid : Raw unit src := by
      refine ⟨⟨present,eq_of_beq sameFile,stored,rfl,rfl,p,sig,proc_,declared,rfl,fun _ => rfl⟩,?_⟩
      intro d h
      cases Option.some.inj (proc_.symm.trans h)
      rfl
    have k : Bound src parent := bound made
    have installed := install valid k
    refine ⟨parent,installed,?_⟩
    rw [bare_self (related.clean installed.plain)]
    rcases related with ⟨resolved,same⟩ | helper
    · exact .inl ⟨same,p,sig,by rw [k.decl]; exact proc_,declared,resolved⟩
    · exact .inr helper

end ViveProofs.Parser.Layout.Retained
