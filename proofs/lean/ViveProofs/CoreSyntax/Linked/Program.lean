-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Linked
import ViveProofs.CoreSyntax.Linked.Inventory
import ViveProofs.CoreSyntax.Linked.Traverse

/-! Resolve each file's procedure inventory under the vocabulary
    of the complete linked module set. A map family can yield
    several procedures. Each other raw declaration yields one. -/
namespace ViveProofs.CoreSyntax.Linked
open Vive.Core (Proc problemAt)
open Vive.Core.Syntax (RawProc)
open Vive.Source (Module Declaration)
open Vive.Frontend (Inputs Vocabulary SourceDeclarations declarations parseInputs parseModule vocabulary procedure parseLinked readBindings)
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

def read (v : Vocabulary) (f : Inputs) (raw : RawProc) := procedure v.types.resolve v.records (v.byteFields f) f.path f.imports (v.scoped f.path raw)

theorem procedures_eq (v : Vocabulary) (f : Inputs) :
    v.procedures f = f.procs.toList.mapM (read v f) := by
  rw [Vocabulary.procedures,(v.fileTypes f).property]
  rfl

def Emits (v : Vocabulary) (f : Inputs) (d : Declaration) (worker : Proc) :=
  ∃ raw, Inputs.classify f.path d = .ok (.proc raw) ∧ read v f raw = .ok worker

def SourceOf (modules : List Module) (scope : Vocabulary) (p : Proc) :=
  ∃ m ∈ modules, ∃ f, parseModule m = .ok f ∧ ∃ d ∈ m.declarations.toList, Emits scope f d p

theorem file_members (module_ : parseModule m = .ok f) (h : (v : Vocabulary).procedures f = .ok ps) :
    p ∈ ps ↔ ∃ d ∈ m.declarations.toList, Emits v f d p := by
  rw [procedures_eq] at h
  simp only [Emits,(mapped _ _ h).2,raw_member module_]
  constructor
  · rintro ⟨raw,⟨d,mem,input⟩,worker⟩
    exact ⟨d,mem,raw,input,worker⟩
  · rintro ⟨d,mem,raw,input,worker⟩
    exact ⟨raw,⟨d,mem,input⟩,worker⟩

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

/-- Every classified procedure contributes one linked worker. -/
theorem Plan.each (h : Plan modules files scope out) (source : m ∈ modules) (decl : d ∈ m.declarations.toList)
    (hit : Inputs.classify (m.file.getD "") d = .ok (.proc root)) :
    ∃ f, parseModule m = .ok f ∧ ∃ p ∈ out.program.procs, read scope f root = .ok p := by
  obtain ⟨all,where_⟩ := mapped _ _ h.sources
  obtain ⟨f,input⟩ := all _ source
  obtain ⟨ps,next⟩ := (expanded _ _ h.procs).1 _ ((where_ _).mpr ⟨m,source,input⟩)
  rw [procedures_eq] at next
  rw [←(inventory input).1] at hit
  obtain ⟨p,run⟩ := (mapped _ _ next).1 _ ((raw_member input).mpr ⟨d,decl,hit⟩)
  exact ⟨f,input,p,h.members.mpr ⟨m,source,f,input,d,decl,root,hit,run⟩,run⟩

def Compiled (modules : List Module) (out : SourceDeclarations) :=
  ∃ prepared files scope, Vive.Frontend.Layouts.resolve modules = .ok prepared ∧ Plan prepared files scope out

theorem declarations_iff : declarations modules = .ok out ↔ Compiled modules out := by
  simp only [declarations,bind_iff,parseLinked_iff,Compiled,exists_and_left]

@[simp] theorem problem_iff : problemAt loc run = .ok x ↔ run = .ok x := by
  cases run <;> simp [problemAt,Except.mapError]

end ViveProofs.CoreSyntax.Linked
