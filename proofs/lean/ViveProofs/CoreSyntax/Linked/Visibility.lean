-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Groups.Resolve
import ViveProofs.CoreSyntax.Frame.Groups.References
import ViveProofs.CoreSyntax.Linked.Source
import ViveProofs.CoreSyntax.Linked.Libraries

/-! At the public declaration reader, any source-spellable foreign
    branded parameter of an ordinary worker identifies an exposed
    word of an original frame. The worker's own type scope resolves
    its word spelling. -/
namespace ViveProofs.CoreSyntax.Linked
open Vive.Source (Module Declaration)
open Vive.Core (Proc)
open Vive.Frontend (Vocabulary declarations)
open Schemas.Groups (Fields Exposed Safe)

def Canonical (d : Declaration) := ∀ src, d.procedure = some src →
  Vive.Frontend.Layouts.protectedRoles d.sourceSlots = [] ∧ Fields src.frame

def ForeignFields (ms : List Module) (path : String) (v : Vocabulary) (p : Proc) :=
  ∀ arg ∈ p.args, ∀ id_ text, arg.brand = some id_ → id_.owner ≠ path → arg.name ∈ Vive.Source.tokens text →
    Exposed ms id_ arg.name ∧ v.types.resolve p.params "word" = .ok arg.ty

private theorem prior (h : Resolved.Arguments resolve ps loc sig xs ys) (mem : a ∈ ys) :
    ∃ f ∈ xs, Resolved.Argument resolve ps loc sig f a := by
  induction h with
  | nil => contradiction
  | cons rel _ ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨_,List.mem_cons_self,rel⟩
    · obtain ⟨x,h,r⟩ := ih m
      exact ⟨x,List.mem_cons_of_mem _ h,r⟩

private theorem word (h : Resolved.Argument resolve ps loc sig f a) (t : f.type = some "word") :
    resolve ps "word" = .ok a.ty := by
  obtain ⟨raw,ty,origins,ann,found,_,rfl⟩ := h
  have normal : Resolved.Annotation "word" "word" none := .plain (.last (by decide))
  simp only [Resolved.spelling,t] at ann
  have eq := (Resolved.annotation_iff (name := f.name)).mpr normal
  have same := Except.ok.inj (eq.symm.trans ((Resolved.annotation_iff (name := f.name)).mpr ann))
  rw [(Prod.mk.inj same).1]
  exact found

theorem Typed.visibility (t : Typed v f d src p) (safe : Safe ms path src.frame) : ForeignFields ms path v p := by
  intro arg mem id_ text tag foreign lex
  obtain ⟨raw,read,eq⟩ := t.signature.2.1
  obtain ⟨_,map_,_⟩ := Resolved.origin_map src.frame raw
  rw [eq,map_] at mem
  obtain ⟨a,old,rfl⟩ := List.mem_map.mp mem
  dsimp only at tag lex ⊢
  obtain ⟨x,member,rel⟩ := prior read old
  obtain ⟨same,_,brand,_⟩ := rel.roles
  rw [brand] at tag
  rw [same] at lex ⊢
  obtain ⟨valid,spelling⟩ := safe _ member _ _ tag foreign lex
  exact ⟨valid,word rel spelling⟩

structure AuthoredWorker (ms : List Module) (v : Vocabulary) (m : Module) (d : Declaration) (p : Proc)
    extends Worker v m d p where
  original : Vive.Source.Procedure
  opening : d.procedure = some original
  canonical : Fields original.frame
  references : Schemas.Groups.Supported ms m original.frame
  libraries : Libraries.Scope m p.imports
  mapped : Schemas.Groups.BodyMap ms m d declaration.body
  prepared : Schemas.Groups.Prepared ms (m.file.getD "") original.frame source.frame

theorem AuthoredWorker.argumentName (w : AuthoredWorker modules v m d p) (at_ : arg ∈ p.args) : Schemas.Groups.Generated arg.name := by
  have mem := List.mem_map_of_mem (f := fun a : Vive.Core.Slot => a.name) at_
  rw [w.typed.signature.2.1.names] at mem
  obtain ⟨f,m,eq⟩ := List.mem_map.mp mem
  change f.name = arg.name at eq
  rw [←eq]
  exact w.prepared.individuals.names f m

theorem declarations_prepared (run : declarations modules = .ok out) :
    ∃ v, ∀ m ∈ modules, ∀ d ∈ m.declarations.toList, Physical d.header.words → Canonical d →
      ∃ p ∈ out.program.procs, Nonempty (AuthoredWorker modules v m d p) := by
  obtain ⟨ms,files,v,layout,plan⟩ := declarations_iff.mp run
  have same := Schemas.Groups.resolved layout
  refine ⟨v,fun m mem d has physical lexical => ?_⟩
  obtain ⟨unit,in_,path,kept⟩ := same.target mem
  obtain ⟨prepared,member,h,info⟩ := kept.target has
  rw [←h.header] at physical
  obtain ⟨file,src,p,input,parse,present,typed⟩ := plan.physical in_ member physical
  have original : ∃ source, d.procedure = some source := by
    cases written : d.procedure with
    | none => have eq := h.identity; simp [parse,written] at eq
    | some source => exact ⟨source,rfl⟩
  obtain ⟨_,declared⟩ := original
  obtain ⟨body,rights⟩ := info (lexical _ declared).1
  have fpath := (inventory input).1.trans (congrArg (fun o : Option String => o.getD "") path)
  obtain ⟨raw,hit,see⟩ := rights src parse
  have fields := (lexical _ hit).2
  obtain ⟨fs,schemas,covered⟩ := Schemas.Groups.covered layout
  have refs : Schemas.Groups.Supported modules m raw.frame := ⟨fs,schemas,covered _ mem _ has _ hit fields⟩
  have libs : Libraries.Scope m p.imports := by
    rw [typed.lexical.2.2.2.2.2.2]
    exact (Libraries.scope input).original (Libraries.same kept fun _ _ r => r.1.header)
  exact ⟨p,present,⟨⟨⟨file,fpath,prepared,h,src,parse,typed⟩,raw,hit,fields,refs,libs,body,see fields⟩⟩⟩

theorem AuthoredWorker.visibility (w : AuthoredWorker ms v m d p) : ForeignFields ms (m.file.getD "") v p :=
  w.typed.visibility w.prepared.safe

theorem declarations_visible (run : declarations modules = .ok out) :
    ∃ v, ∀ m ∈ modules, ∀ d ∈ m.declarations.toList, Physical d.header.words → Canonical d →
      ∃ p ∈ out.program.procs, Nonempty (Worker v m d p) ∧ ForeignFields modules (m.file.getD "") v p := by
  obtain ⟨v,all_⟩ := declarations_prepared run
  refine ⟨v,fun m mem d has physical lexical => ?_⟩
  obtain ⟨p,member,⟨w⟩⟩ := all_ m mem d has physical lexical
  exact ⟨p,member,⟨w.toWorker⟩,w.visibility⟩

end ViveProofs.CoreSyntax.Linked
