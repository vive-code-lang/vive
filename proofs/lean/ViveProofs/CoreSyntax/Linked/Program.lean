-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Linked
import ViveProofs.CoreSyntax.Linked.Inventory
import ViveProofs.CoreSyntax.Linked.Traverse

/-! Resolve each file's procedure inventory under the vocabulary
    of the complete linked module set. A map family can yield
    several procedures. Each other raw declaration yields one. -/
namespace ViveProofs.CoreSyntax.Linked
open Vive.Core (Proc)
open Vive.Core.Syntax (RawProc)
open Vive.Source (Module Declaration)
open Vive.Frontend (Inputs Vocabulary SourceDeclarations parseInputs parseModule vocabulary procedure parseLinked readBindings)
open Header (bind_iff)

structure Plan (modules : List Module) (files : List Inputs) (scope : Vocabulary) (out : SourceDeclarations) : Prop where
  inputs : parseInputs modules = .ok files
  types : vocabulary files = .ok scope
  initializers : Vive.Frontend.checkFieldDefaults modules scope.records = .ok ()
  records : out.program.records = scope.records
  layouts : out.byteLayouts = scope.fields
  procs : files.flatMapM scope.procedures = .ok out.program.procs
  names : Vive.Core.ProcedureScope.checkNames out.program.procs = .ok ()
  methods : readBindings scope.types.resolve files = .ok out.program.bindings

theorem parseLinked_iff : parseLinked modules = .ok out ↔ ∃ files scope, Plan modules files scope out := by
  unfold parseLinked
  simp only [bind_iff,pure,Except.pure,Except.ok.injEq]
  constructor
  · rintro ⟨files,input,v,scope,⟨⟩,checked,ps,proc,⟨⟩,unique,ms,bind,rfl⟩
    exact ⟨files,v,input,scope,checked,rfl,rfl,proc,unique,bind⟩
  · rintro ⟨files,v,h⟩
    exact ⟨files,h.inputs,v,h.types,(),h.initializers,_,h.procs,(),h.names,_,h.methods,by rw [←h.records,←h.layouts]⟩

theorem Plan.sources (h : Plan ms files v out) : ms.mapM parseModule = .ok files := by
  have inputs := h.inputs
  simp only [parseInputs,bind_iff] at inputs
  obtain ⟨_,_,_,_,parsed⟩ := inputs
  exact parsed

def read (v : Vocabulary) (f : Inputs) (raw : RawProc) := procedure v.types.resolve v.records v.fields f.path f.imports (v.scoped f.path raw)

def Expands (v : Vocabulary) (root raw : RawProc) := ∃ rs, v.expand root = .ok rs ∧ raw ∈ rs

def Emits (v : Vocabulary) (f : Inputs) (d : Declaration) (worker : Proc) :=
  ∃ root raw, Inputs.classify f.path d = .ok (.proc root) ∧ Expands v root raw ∧ read v f raw = .ok worker

def SourceOf (modules : List Module) (scope : Vocabulary) (p : Proc) :=
  ∃ m ∈ modules, ∃ f, parseModule m = .ok f ∧ ∃ d ∈ m.declarations.toList, Emits scope f d p

private theorem stage {v : Vocabulary} (h : v.procedures f = .ok ps) :
    ∃ raws, f.procs.toList.flatMapM v.expand = .ok raws ∧ raws.mapM (read v f) = .ok ps := (bind_iff ..).mp h

theorem file_members (module_ : parseModule m = .ok f) (h : (v : Vocabulary).procedures f = .ok ps) :
    p ∈ ps ↔ ∃ d ∈ m.declarations.toList, Emits v f d p := by
  obtain ⟨raws,rs,procs⟩ := stage h
  simp only [Emits,Expands,(mapped _ _ procs).2,(expanded _ _ rs).2,raw_member module_]
  constructor
  · rintro ⟨raw,⟨root,⟨d,mem,input⟩,outputs⟩,worker⟩
    exact ⟨d,mem,root,raw,input,outputs,worker⟩
  · rintro ⟨d,mem,root,raw,input,outputs,worker⟩
    exact ⟨raw,⟨root,⟨d,mem,input⟩,outputs⟩,worker⟩

theorem Plan.members (h : Plan modules files scope out) : p ∈ out.program.procs ↔ SourceOf modules scope p := by
  obtain ⟨_,which⟩ := mapped _ _ h.sources
  obtain ⟨all,select_⟩ := expanded _ _ h.procs
  rw [select_]
  constructor
  · rintro ⟨f,member,ps,read,found⟩
    obtain ⟨m,has,input⟩ := (which _).mp member
    exact ⟨m,has,f,input,(file_members input read).mp found⟩
  · rintro ⟨m,has,f,input,selection⟩
    have member := (which _).mpr ⟨m,has,input⟩
    obtain ⟨ps,read⟩ := all _ member
    exact ⟨f,member,ps,read,(file_members input read).mpr selection⟩

/-- Every selected root is expanded, and every resulting instance
    is read and published into the final procedure inventory. -/
theorem Plan.each (h : Plan modules files scope out) (source : m ∈ modules) (decl : d ∈ m.declarations.toList)
    (hit : Inputs.classify (m.file.getD "") d = .ok (.proc root)) :
    ∃ f group, parseModule m = .ok f ∧ scope.expand root = .ok group ∧
      ∀ raw ∈ group, ∃ p ∈ out.program.procs, read scope f raw = .ok p := by
  obtain ⟨all,where_⟩ := mapped _ _ h.sources
  obtain ⟨f,input⟩ := all _ source
  obtain ⟨ps,next⟩ := (expanded _ _ h.procs).1 _ ((where_ _).mpr ⟨m,source,input⟩)
  obtain ⟨rs,parts,typed⟩ := stage next
  rw [←(inventory input).1] at hit
  have contains := (raw_member input).mpr ⟨d,decl,hit⟩
  obtain ⟨entries,which⟩ := expanded _ _ parts
  obtain ⟨group,accept⟩ := entries _ contains
  refine ⟨f,group,input,accept,fun r in_ => ?_⟩
  have mem := (which _).mpr ⟨root,contains,group,accept,in_⟩
  obtain ⟨p,run⟩ := (mapped _ _ typed).1 _ mem
  exact ⟨p,h.members.mpr ⟨m,source,f,input,d,decl,root,r,hit,⟨group,accept,in_⟩,run⟩,run⟩

end ViveProofs.CoreSyntax.Linked
