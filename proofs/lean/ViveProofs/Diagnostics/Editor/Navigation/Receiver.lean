-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.State.Project
import ViveProofs.Diagnostics.Editor.State.Reader
import ViveProofs.Diagnostics.Editor.Navigation.Inventory

/-! Receiver entries use the actual lowered target and a token from the corresponding source row. -/
namespace ViveProofs.Diagnostics.Editor.Navigation
open Vive.Editor

private theorem preferred_name {key name : String} (names : Vive.Source.Symbols)
    (hit : (Vive.Source.preferredNames names)[key]? = some name) : names[name]? = some key := by
  rw [Vive.Source.preferredNames,Std.HashMap.fold_eq_foldl_toList] at hit
  let add := fun (m : Vive.Source.Symbols) (x : String × String) =>
    m.insert x.2 (Vive.Source.preferredSpelling x.1 m[x.2]?)
  let valid := fun (m : Vive.Source.Symbols) => m[key]? = some name → names[name]? = some key
  have collect (xs : List (String × String)) (m : Vive.Source.Symbols)
      (listed : ∀ x ∈ xs, x ∈ names.toList) (prior : valid m) : valid (xs.foldl add m) := by
    induction xs generalizing m with
    | nil => exact prior
    | cons x xs ih =>
      apply ih (add m x) (by intro y h; exact listed _ (List.mem_cons_of_mem _ h))
      have from_ := listed x List.mem_cons_self
      rcases x with ⟨label,id⟩
      intro here
      simp only [add,Std.HashMap.getElem?_insert] at here
      split at here
      · rename_i same
        cases beq_iff_eq.mp same
        have selected := Option.some.inj here
        rw [Std.HashMap.mem_toList_iff_getElem?_eq_some] at from_
        cases h : m[key]? <;> simp only [h,Vive.Source.preferredSpelling] at selected
        · cases selected; exact from_
        · split at selected <;> cases selected
          · exact from_
          · exact prior h
      · exact prior here
  exact collect names.toList {} (by simp) (by simp [valid]) hit

/-- If the lowered key is present, use it directly. Otherwise any
    alternate spelling must resolve to that key in this file. -/
def MethodTarget (i : Index) (name key : String) : Prop :=
  name = key ∨ ¬i.globals.contains key ∧ (i.calls.fileScope.elim {} (·.procedures))[name]? = some key

theorem method_name (i : Index) (key : String) : MethodTarget i (i.methodName key) key := by
  unfold MethodTarget Index.methodName
  split
  · exact .inl rfl
  · rename_i missing
    let ns := i.calls.fileScope.elim {} (·.procedures)
    let label := ((Vive.Source.preferredNames ns)[key]?).getD key
    change label = key ∨ ¬i.globals.contains key ∧ ns[label]? = some key
    unfold label
    cases hit : (Vive.Source.preferredNames ns)[key]?
    · exact .inl rfl
    · exact .inr ⟨missing,preferred_name ns hit⟩

/-- The row contains a token at the selected position and the symbol
    names the callee of the lowered call on that row. -/
def Receiver (i : Index) (line : Vive.Source.Line) (p : Pos) (s : Symbol) : Prop :=
  ∃ call, line.content.call? = .ok (some call) ∧
    ∃ t ∈ i.doc.row line.number, i.doc.start t = p ∧
      ∃ (key : String) (target : Symbol), MethodTarget i key (Vive.Source.Targets.name call.target) ∧
        i.callee? p key = some target ∧ s = {target with name := key}

theorem receiver_call (selected : i.methodUse? line = some (p,s)) : Receiver i line p s := by
  unfold Index.methodUse? Index.methodAt? at selected
  split at selected <;> try contradiction
  simp only [bind, Option.bind_eq_some] at selected
  obtain ⟨pos,_,_,_,parsed,_,_,_,token,site,_,_,target,lookup,equal⟩ := selected
  cases Option.some.inj equal
  exact ⟨_,by assumption,token,Array.mem_of_getElem? site,rfl,_,target,method_name _ _,lookup,rfl⟩

def Lowered (i : Index) (units : List Vive.Source.Module) (file : String) (p : Pos) (sym : Symbol) :=
  ∃ u ∈ units, ∃ d ∈ u.declarations, d.procedure.isSome ∧ d.header.file = some file ∧
    ∃ line ∈ d.body, Receiver i line p sym

/-- A new entry came from a procedure of this file in the supplied modules. -/
theorem receiver_site {i : Index} (hit : (i.bodyUses units file namespaces visible).methodSites[p]? = some sym) :
    i.methodSites[p]? = some sym ∨ Lowered i units file p sym := by
  let present := fun (sites : BodySites) => sites.methods[p]? = some sym
  revert hit
  unfold Index.methodSites Index.bodyUses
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
    simp only [Id.run,present] at got
    split at got <;> try exact .inl got
    next point entry resolved =>
      rcases inserted got with old | ⟨rfl,rfl⟩
      · exact .inl old
      · split at resolved <;> try contradiction
        exact .inr ⟨u,hu,d,Array.mem_toList.mp hd,current.1,current.2,
          line,Array.mem_toList.mp hl,receiver_call resolved⟩

@[local simp] private theorem frame_sites (i : Index) : (i.frames ps prefixes).lowered = i.lowered := rfl

/-- Package indexing keeps the call's source module and its path within
    the package selected for this document. -/
theorem image_receiver (hit : (Project.index doc spec img deps a).methodSites[p]? = some s) :
    ∃ i, i.doc = doc ∧ Lowered i a.modules
      (Project.documentKey spec.request doc.path) p s := by
  obtain ⟨idx,ps,prefixes,start,done_⟩ := State.frame_setup (spec := spec) (img := img) (deps := deps) (a := a) doc
  rw [done_,Index.methodSites,frame_sites,←Index.methodSites] at hit
  rcases receiver_site hit with old | source
  · have empty : (Project.privateHeaders idx img).methodSites = {} := congrArg Prod.snd start
    simp [empty] at old
  · have page : (Project.privateHeaders idx img).doc = doc := congrArg (fun e => e.1.doc) start
    exact ⟨_,page,source⟩

@[local simp] private theorem type_sites (i : Index) :
    (i.frameTypes docs units rs file keys expansion).lowered = i.lowered := rfl

@[local simp] private theorem header_sites (i : Index) :
    (i.headers docs names calls).lowered = i.lowered := rfl

@[local simp] private theorem empty_sites : (Thunk.pure ({} : BodySites)).get.methods = {} := rfl

open Returned

/-- The modules came from the load performed by this editor request. -/
theorem physical_receiver (run : Returned (Vive.Editor.physical doc files library?) u idx v)
    (hit : idx.methodSites[p]? = some sym) :
    ∃ providers after data next modules i,
      Returned (Vive.Surface.ModuleGraph.providerPaths library?.toList files) u providers after ∧
      Returned (Vive.Source.loadEntry doc.path files.toList providers) after data next ∧
      data.modules = .ok modules ∧ i.doc = doc ∧ Lowered i modules doc.path p sym := by
  unfold Vive.Editor.physical at run
  obtain ⟨providers,after,paths,run⟩ := then_.mp run
  obtain ⟨data,next,read,run⟩ := then_.mp run
  simp only [proceed] at run
  obtain ⟨calls,_,_,run⟩ := then_.mp run
  unfold Index.methodSites at hit
  repeat' first
    | rw [←(given.mp run).1] at hit; simp only [frame_sites,type_sites,header_sites] at hit
    | split at run
  all_goals try simp at hit
  all_goals
    rw [←Index.methodSites] at hit
    rcases receiver_site hit with earlier | source
    · simp [Index.methodSites] at earlier
    · refine ⟨providers,after,data,next,_,_,paths,read,by assumption,?_,source⟩
      simp only [State.types,State.headers]

end ViveProofs.Diagnostics.Editor.Navigation
