-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Prototypes.Partition
import ViveProofs.Effects.Package.Implementation.Link

/-! One linked unit per parsed input file, preserving file order
    after the exact prefix of required definitions. -/
namespace ViveProofs.Effects.Package.Preparation
open Vive.Surface
open Vive.Surface.Package
open LocalUnits (Bindings bindFrame bindings bundle fileScope)
open Vive.Core.Result (bind_ok)
open ViveProofs.Surface.Rewrite (Paired Ordered)

abbrev SourceUnit := String × ParsedModule

private theorem frame_independent (xs : List (Decl × String)) (a b : Bindings) (eq : a.calls = b.calls) :
    (xs.foldl (bindFrame m path) a).calls = (xs.foldl (bindFrame m path) b).calls := by
  induction xs generalizing a b with
  | nil => exact eq
  | cons x xs ih => apply ih; simp [bindFrame,eq]

def calls (m : Interface) (file : String) (rows : Array (Decl × String)) := (bindings m file rows {}).calls

theorem frame_calls (m p rows initial) : (bindings m p rows initial).calls = calls m p rows := by
  unfold bindings calls
  unfold bindings
  rw [←Array.foldl_toList,←Array.foldl_toList]
  exact frame_independent _ _ _ rfl

def FileRead (i : Inputs) (env : TypeEnv) (deps : Frame.Callables) (file : InputFile) (row : SourceUnit) :=
  row.1 = file.disk ∧ ∃ parsed owner ctx, file.parsed = some parsed ∧ i.scope.module? file.module = .ok owner ∧
    fileScope i owner file parsed = .ok ctx ∧
    let supplemental := ctx.imports parsed env deps
    linked i.scope owner file.disk (bundle (Prototypes.bodies owner parsed) supplemental) (calls owner file.disk supplemental) = .ok row.2

private theorem appended (pass : LocalUnits.append i env deps acc file = .ok out) :
    (file.parsed = none ∧ out = acc) ∨ ∃ row, FileRead i env deps file row ∧ out.sources = acc.sources.push row := by
  unfold LocalUnits.append at pass
  cases e : file.parsed <;> rw [e] at pass
  · exact .inl ⟨rfl,(Except.ok.inj pass).symm⟩
  obtain ⟨m,owner,pass⟩ := bind_ok pass
  obtain ⟨ctx,process,pass⟩ := bind_ok pass
  obtain ⟨defs,group_,pass⟩ := bind_ok pass
  obtain ⟨linked_,link,pass⟩ := bind_ok pass
  rw [Prototypes.body_order group_ rfl] at link
  cases pass
  refine .inr ⟨(file.disk,linked_),⟨rfl,_,m,ctx,e,owner,process,?_⟩,rfl⟩
  simpa only [frame_calls,Prototypes.bodies] using link

theorem FileRead.hasSource (h : FileRead i env deps file row) : file.parsed.isSome := by
  obtain ⟨_,_,_,_,src,_⟩ := h
  simp [src]

private theorem files {xs : List InputFile} (run : xs.foldlM (LocalUnits.append i env deps) acc = .ok out) :
    ∃ rows, Ordered (FileRead i env deps) (xs.filter (·.parsed.isSome)) rows ∧
      out.sources.toList = acc.sources.toList ++ rows := by
  induction xs generalizing acc with
  | nil => cases run; exact ⟨[],by simp [Ordered],by simp⟩
  | cons file xs ih =>
    obtain ⟨x,ok,run⟩ := bind_ok run
    obtain ⟨ys,pair,seen⟩ := ih run
    rcases appended ok with ⟨off,rfl⟩ | ⟨row,read,update⟩
    · exact ⟨ys,by simpa [off] using pair,seen⟩
    refine ⟨row::ys,?_,by simpa [update] using seen⟩
    simpa [read.hasSource] using Ordered.cons.mpr ⟨read,pair⟩

theorem local_units (load : LocalUnits.load i env deps required = .ok out) :
    ∃ rows, Paired (FileRead i env deps) i.localSources rows ∧ out.sources = required ++ rows := by
  rw [LocalUnits.load,←Array.foldlM_toList] at load
  obtain ⟨rows,h,eq⟩ := files load
  refine ⟨rows.toArray,?_,Array.toList_inj.mp (by simpa using eq)⟩
  change Ordered _ i.localSources.toList rows
  simpa [Inputs.localSources] using h

theorem required_prefix (load : LocalUnits.load i env deps required = .ok out) :
    required.toList <+: out.sources.toList := by
  obtain ⟨rows,_,eq⟩ := local_units load
  rw [eq,Array.toList_append]
  exact ⟨_,rfl⟩

theorem selected (load : LocalUnits.load i env deps required = .ok out) (mem : file ∈ i.units) (has : file.parsed.isSome) :
    ∃ row ∈ out.sources, FileRead i env deps file row := by
  obtain ⟨rows,pair,eq⟩ := local_units load
  obtain ⟨row,hit,read⟩ := pair.mem_left (show file ∈ i.localSources from Array.mem_filter.mpr ⟨mem,has⟩)
  exact ⟨row,by simp [eq,hit],read⟩

theorem provenance (load : LocalUnits.load i env deps required = .ok out) (mem : row ∈ out.sources) :
    row ∈ required ∨ ∃ file ∈ i.units, FileRead i env deps file row := by
  obtain ⟨rows,pair,eq⟩ := local_units load
  rw [eq,Array.mem_append] at mem
  rcases mem with mem|seen
  · exact .inl mem
  obtain ⟨file,found,read⟩ := pair.mem_right seen
  exact .inr ⟨file,(Array.mem_filter.mp found).1,read⟩

theorem FileRead.declaration (read : FileRead i env deps file row) (src : file.parsed = some parsed)
    (mem : d ∈ parsed.declarations) (kept : ∀ m, i.scope.module? file.module = .ok m → Prototypes.keep m d) :
    ∃ owner ctx, i.scope.module? file.module = .ok owner ∧ ctx.owner = owner ∧ ctx.file = file.disk ∧
      ∃ r ∈ row.2.declarations, linkDeclaration ctx d = .ok r := by
  obtain ⟨_,_,m,ctx,parsed_,mod,_,link⟩ := read
  cases Option.some.inj (src.symm.trans parsed_)
  obtain ⟨_,hit,done_⟩ := (Implementation.declarations link).mem_left (Array.mem_append.mpr (.inl (Prototypes.mem_body.mpr ⟨mem,kept _ mod⟩)))
  exact ⟨m,_,mod,rfl,rfl,_,hit,done_⟩

end ViveProofs.Effects.Package.Preparation
