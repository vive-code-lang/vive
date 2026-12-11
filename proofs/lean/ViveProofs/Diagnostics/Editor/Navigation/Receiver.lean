-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.State.Project
import ViveProofs.Diagnostics.Editor.State.Reader
import ViveProofs.Diagnostics.Editor.Navigation.Inventory

/-! Receiver entries use the actual lowered target and a token from the corresponding source row. -/
namespace ViveProofs.Diagnostics.Editor.Navigation
open Vive.Editor

/-- The row contains a token at the selected position and the symbol
    names the callee of the lowered call on that row. -/
def Receiver (i : Index) (line : Vive.Source.Line) (p : Pos) (s : Symbol) : Prop :=
  ∃ call, line.content.call? = .ok (some call) ∧
    ∃ t ∈ i.doc.row line.number, i.doc.start t = p ∧
      ∃ target, i.callee? p (Vive.Source.Targets.name call.target) = some target ∧
        s = {target with name := Vive.Source.Targets.name call.target}

theorem receiver_call (selected : i.methodUse? line = some (p,s)) : Receiver i line p s := by
  unfold Index.methodUse? at selected
  split at selected <;> try contradiction
  simp only [bind, Option.bind_eq_some] at selected
  obtain ⟨pos,_,_,_,parsed,_,_,_,token,site,_,_,target,lookup,equal⟩ := selected
  cases Option.some.inj equal
  exact ⟨_,by assumption,token,Array.mem_of_getElem? site,rfl,target,lookup,rfl⟩

def Lowered (i : Index) (units : List Vive.Source.Module) (file : String) (p : Pos) (sym : Symbol) :=
  ∃ u ∈ units, ∃ d ∈ u.declarations, d.procedure.isSome ∧ d.header.file = some file ∧
    ∃ line ∈ d.body, Receiver i line p sym

/-- A new entry came from a procedure of this file in the supplied modules. -/
theorem receiver_site {i : Index} (hit : (i.methodUses units file).methodSites[p]? = some sym) :
    i.methodSites[p]? = some sym ∨ Lowered i units file p sym := by
  let present := fun (sites : Std.HashMap Pos Symbol) => sites[p]? = some sym
  revert hit
  unfold Index.methodUses
  index_loops
  intro hit
  apply origin present hit
  intro u hu sites found
  apply origin present found
  intro d hd names seen
  simp only [Id.run] at seen
  split at seen <;> try exact .inl seen
  next current =>
    simp only [Bool.and_eq_true,beq_iff_eq] at current
    apply origin present seen
    intro line hl entries got
    simp only [Id.run] at got
    split at got <;> try exact .inl got
    next point entry resolved =>
      rcases inserted got with old | ⟨rfl,rfl⟩
      · exact .inl old
      · exact .inr ⟨u,hu,d,Array.mem_toList.mp hd,current.1,current.2,
          line,Array.mem_toList.mp hl,receiver_call resolved⟩

@[local simp] private theorem frame_sites (i : Index) : (i.frames ps).methodSites = i.methodSites :=
  congrArg Prod.snd (State.frames_entries i)

/-- Package indexing keeps the call's source module and its path within
    the package selected for this document. -/
theorem image_receiver (hit : (Project.index doc spec img deps a).methodSites[p]? = some s) :
    ∃ i, i.doc = doc ∧ Lowered i a.modules
      (spec.request.identity ++ "/" ++ doc.path.drop (spec.request.directory.length+1)) p s := by
  let disk := doc.path.drop (spec.request.directory.length+1)
  have same : (Project.index doc spec img deps a).methodSites =
      (Project.frameIndex doc spec img deps a disk).methodSites :=
    congrArg Prod.snd (State.image_inspection doc)
  obtain ⟨idx,ps,start,done_⟩ := State.frame_setup (spec := spec) (img := img) (deps := deps) (a := a) (disk := disk) doc
  rw [same,done_,frame_sites] at hit
  rcases receiver_site hit with old | source
  · have empty : (Project.privateHeaders idx img).methodSites = {} := congrArg Prod.snd start
    simp [empty] at old
  · have page : (Project.privateHeaders idx img).doc = doc := congrArg (fun e => e.1.doc) start
    exact ⟨_,page,source⟩

@[local simp] private theorem optional_sites {fs : Option Vive.Surface.Frontend} (i : Index) :
    (fs.elim i i.frameValues).methodSites = i.methodSites := by cases fs <;> rfl

@[local simp] private theorem type_sites (i : Index) :
    (i.frameTypes docs units rs file).methodSites = i.methodSites :=
  congrArg Prod.snd (State.types_entries i)

@[local simp] private theorem header_sites (i : Index) :
    (i.headers docs names calls).methodSites = i.methodSites :=
  congrArg Prod.snd (State.headers_entries i)

open Returned

/-- The modules came from the load performed by this editor request. -/
theorem physical_receiver (run : Returned (Vive.Editor.physical doc files graph library?) u idx v)
    (hit : idx.methodSites[p]? = some sym) :
    ∃ providers after data fs next modules i,
      Returned (Vive.Surface.ModuleGraph.providerPaths library?.toList files) u providers after ∧
      Returned (Vive.Source.loadEntry doc.path files.toList graph providers) after (data,fs) next ∧
      data.modules = .ok modules ∧ i.doc = doc ∧ Lowered i modules doc.path p sym := by
  unfold Vive.Editor.physical at run
  obtain ⟨providers,after,paths,run⟩ := then_.mp run
  obtain ⟨⟨data,fs⟩,next,read,run⟩ := then_.mp run
  simp only [proceed] at run
  obtain ⟨calls,_,_,run⟩ := then_.mp run
  repeat' first
    | cases (given.mp run).1; simp only [frame_sites,type_sites,optional_sites,header_sites] at hit
    | split at run
  all_goals try simp at hit
  all_goals
    rcases receiver_site hit with earlier | source
    · simp at earlier
    · refine ⟨providers,after,data,fs,next,_,_,paths,read,by assumption,?_,source⟩
      simp only [State.types,State.optional,State.headers]

end ViveProofs.Diagnostics.Editor.Navigation
