-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Loader.Header
import ViveProofs.Parser.Family.Loader.Interface

/-! The provider pass retains the last applicable physical source
    for each file name. A declared Surface module supplies its
    interface directly. Preparing a physical file uses its captured
    template imports and the local nominal type bindings. -/
namespace ViveProofs.Parser.Family
open Vive.Source (Files Texts FrameSource FrameInterface FamilyMap prepareFrame)
open Vive.Surface.Frame (TypeNames Callables DeclarationFamilies)
open Vive.Core.Result (bind_ok)
namespace Loader
open Scope (Last Prefer)
open Std (HashMap)

abbrev Frames := HashMap String FrameSource
abbrev Types := String → TypeNames

def callers (f : Files) (focus : Option String) (seed : Callables) :=
  let values := f.texts.length > 1 || !seed.own.isEmpty
  f.texts.filterMap fun (file,src) =>
    if values || focus == some file || f.frames.contains file || Vive.Source.needsFrameImports src values then some file else none

def plans (f : Files) (env : FamilyMap) (focus : Option String) (seed : Callables) (base : Types) : Except String Vive.Source.HeaderScopes :=
  let sources := f.expansions env
  let scopes := (callers f focus seed).map fun path => (path,Thunk.mk fun _ => Vive.Source.reachableFiles f.dependencies path)
  let types := f.headerTypes (f.nominalScope sources scopes) seed base (f.dimensions sources {})
  f.headerScopes sources types {} (Thunk.mk fun _ => f.publicImports)

abbrev HeaderBindings := String → Vive.Source.HeaderBindings

def bindings (f : Files) (env : FamilyMap) (focus : Option String) (seed : Callables) (base : Types) : HeaderBindings :=
  (plans f env focus seed base).toOption.getD (fun _ => {})

def Candidate (f : Files) (env : FamilyMap) (types : HeaderBindings) (key : String) (item : String × String) (p : FrameSource) :=
  item.1 = key ∧ f.declaredModule? key = none ∧ Ready item.2 (some key) (f.importedFamilies env key) false (types key) p (f.declarationCodes {} key)

def Prepared (f : Files) (env : FamilyMap) (types : HeaderBindings) (key : String) (p : FrameSource) :=
  Last (Candidate f env types key) f.texts p

def Cached (files : Files) (env : FamilyMap) (types : HeaderBindings) (cache : Frames) :=
  ∀ k v, cache[k]? = some v ↔ Prepared files env types k v

private theorem insert {f : Files} (notDeclared : f.declaredModule? file = none)
    (hit : prepareFrame src (some file) (f.importedFamilies env file) false (ty file) (f.declarationCodes {} file) = .ok loaded) (cache : Frames) :
    (cache.insert file loaded)[key]? = some p ↔ Prefer (Candidate f env ty key (file,src)) (cache[key]? = some ·) p := by
  by_cases self : file = key
  · subst file; simp [Candidate,Prefer,Scope.Empty,notDeclared,←prepare_iff,hit]
  · simp [Candidate,Prefer,Scope.Empty,self,HashMap.getElem?_insert]

private theorem skip {f : Files} (declared : f.declaredModule? file = some m) (cache : Frames) :
    cache[key]? = some p ↔ Prefer (Candidate f env ty key (file,src)) (cache[key]? = some ·) p := by
  by_cases self : file = key
  · subst file; simp [Candidate,Prefer,Scope.Empty,declared]
  · simp [Candidate,Prefer,Scope.Empty,self]

theorem bound {start : Files} (bind_ : start.bindFrameImports focus seed symbol types = .ok result) :
    ∃ f, start.bindFileNames = .ok f ∧
      ((callers f focus seed = [] ∧ result = f) ∨
       (callers f focus seed ≠ [] ∧ ∃ env, f.availableFamilies = .ok env ∧
          Cached f env (bindings f env focus seed types) result.preparedFrames ∧ Visible f (callers f focus seed) result.frameImports)) := by
  unfold Files.bindFrameImports at bind_
  obtain ⟨linked,names,h⟩ := bind_ok bind_
  refine ⟨linked,names,?_⟩
  dsimp only at h
  split at h
  · rename_i no
    change (callers linked focus seed).isEmpty = true at no
    exact .inl ⟨List.isEmpty_iff.mp no,(Except.ok.inj h).symm⟩
  · rename_i any_
    change ¬(callers linked focus seed).isEmpty = true at any_
    refine .inr ⟨mt List.isEmpty_iff.mpr any_,?_⟩
    obtain ⟨_,_,h⟩ := bind_ok h
    obtain ⟨env,loaded,h⟩ := bind_ok h
    obtain ⟨scopes,plan,h⟩ := bind_ok h
    change plans linked env focus seed types = .ok scopes at plan
    have eq : bindings linked env focus seed types = scopes := by unfold bindings; rw [plan]; rfl
    obtain ⟨state,read,h⟩ := bind_ok h
    simp only [Files.expansions,List.forIn_map] at read
    have made : Cached linked env (bindings linked env focus seed types) state.2.2.1 := by
      rw [eq]
      intro key val
      have run := Scope.iterate read (pick:=Candidate linked env scopes key)
        (lookup:=fun s (v : FrameSource) => s.2.2.1[key]? = some v) (v:=val) (by
          rintro ⟨file,src⟩ ⟨codes,views,frames,calls,shapes⟩ after_ step
          dsimp only at step
          cases kind : linked.declaredModule? file <;> simp only [kind] at step
          · obtain ⟨p,hit,step⟩ := bind_ok step
            cases Except.ok.inj step
            have inventory : linked.availableFamilies.toOption.getD {} = env := by rw [loaded]; rfl
            have same : linked.declarationCodes {} file (Thunk.mk fun _ => linked.declarationIndex {} {} env) =
                linked.declarationCodes {} file := by rw [inventory]
            rw [same] at hit
            exact ⟨_,rfl,fun _ => insert kind hit frames⟩
          · obtain ⟨_,_,step⟩ := bind_ok step
            cases Except.ok.inj step
            exact ⟨_,rfl,fun _ => skip kind frames⟩)
      exact run.trans (Scope.Search.no_initial (by simp [Scope.Empty]))
    have providers : Provides linked env state.2.1 := by
      intro key
      have setup := assign read (name:=Prod.fst) (key:=key) (want:=env.getD key {})
        (seen:=fun s => s.2.1[key]?.map FrameInterface.families) (by
          rintro ⟨file,src⟩ ⟨codes,views,frames,calls,shapes⟩ after_ step
          dsimp only at step
          cases kind : linked.declaredModule? file <;> simp only [kind] at step
          all_goals
            obtain ⟨_,_,step⟩ := bind_ok step
            cases Except.ok.inj step
            exact ⟨_,rfl,assigned (project:=FrameInterface.families) (value:=fun k => env.getD k {}) rfl⟩)
      simpa using setup
    obtain ⟨codes,views,frames,calls,shapes⟩ := state
    obtain ⟨_,_,h⟩ := bind_ok h
    obtain ⟨shapeMap,_,h⟩ := bind_ok h
    obtain ⟨out,visit,h⟩ := bind_ok h
    have visible : Visible linked (callers linked focus seed) out := by
      intro key
      have setup := assign visit (name:=Prod.fst) (key:=key) (want:=Scope.Visible linked key)
        (seen:=fun table => table[key]?.map view) (by
          rintro ⟨file,paths⟩ table after_ step
          dsimp only at step
          cases Except.ok.inj step
          refine ⟨_,rfl,assigned (project:=view) (value:=Scope.Visible linked) ?_⟩
          split <;> exact imported (providers.aligned loaded) loaded)
      let keys := callers linked focus seed
      let bindPath := fun file => (file,Thunk.mk fun _ => Vive.Source.reachableFiles linked.dependencies file)
      have proj : (keys.map bindPath).map Prod.fst = keys := by
        rw [List.map_map]
        exact List.map_id keys
      change _ = (if key ∈ (keys.map bindPath).map Prod.fst then _ else _) at setup
      rw [proj] at setup
      simpa using setup
    cases Except.ok.inj h
    exact ⟨env,loaded,made,visible⟩

end Loader

end ViveProofs.Parser.Family
