-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Binding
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

private def expansions (f : Files) (env : FamilyMap) :=
  let index := Thunk.mk fun _ => f.declarationIndex {} {} env
  f.expansions (fun path => f.importedFamilies env path) (fun path => f.declarationCodes {} path index)

def plans (f : Files) (env : FamilyMap) (focus : Option String) (seed : Callables) (base : Types) : Except String Vive.Source.HeaderScopes :=
  let sources := expansions f env
  let scopes := (callers f focus seed).map fun path => (path,Vive.Source.importsFor f.dependencies path)
  let types := f.headerTypes (f.nominalScope sources scopes) seed base (f.dimensions sources {})
  f.headerScopes sources types {} (Thunk.mk fun _ => f.publicImports)

structure Selection where
  names : Vive.Source.HeaderBindings
  rule? : Option Vive.Surface.Frame.StatementRule

def Selection.templates (s : Selection) (base : Vive.Surface.Frame.TemplateScope) :=
  base.withRule (s.rule? <|> base.published.rule?)

abbrev Choices := String → String → Selection

def choose (f : Files) (env : FamilyMap) (scopes : Vive.Source.HeaderScopes)
    (imports : HashMap String FrameInterface) (file src : String) : Selection :=
  let names := scopes file
  let deps := f.importedFamilies env file
  let raw := prepareFrame src (some file) deps false names (f.declarationCodes {} file)
  ⟨names,raw.toOption.bind (Vive.Source.statementRule? src deps (env.getD file {}) imports[file]?)⟩

def bindings (f : Files) (env : FamilyMap) (focus : Option String) (seed : Callables) (base : Types)
    (imports : HashMap String FrameInterface) : Choices :=
  choose f env ((plans f env focus seed base).toOption.getD (fun _ => {})) imports

private theorem replay (deps : Vive.Surface.Frame.TemplateScope) :
    let draft := prepareFrame src (some file) deps false names codes
    let choice : Selection := ⟨names,draft.toOption.bind select⟩
    Vive.Source.finishHeader file src deps names codes select draft =
      prepareFrame src (some file) (choice.templates deps) false names codes := by
  dsimp only
  cases made : prepareFrame src (some file) deps false names codes with
  | error msg => exact made.symm
  | ok header =>
    simp only [Vive.Source.finishHeader,Except.toOption,Option.bind,bind,Except.bind]
    cases rule : select header with
    | none => exact made.symm
    | some r => rfl

def Candidate (f : Files) (env : FamilyMap) (types : Choices) (key : String) (item : String × String) (p : FrameSource) :=
  let pick := types key item.2
  item.1 = key ∧ f.declaredModule? key = none ∧
    Ready item.2 (some key) (pick.templates (f.importedFamilies env key)) false pick.names p (f.declarationCodes {} key)

def Prepared (f : Files) (env : FamilyMap) (types : Choices) (key : String) (p : FrameSource) :=
  Last (Candidate f env types key) f.texts p

def Cached (files : Files) (env : FamilyMap) (types : Choices) (cache : Frames) :=
  ∀ k v, cache[k]? = some v ↔ Prepared files env types k v

private theorem insert {f : Files} {ty : Choices} (notDeclared : f.declaredModule? file = none)
    (hit : prepareFrame src (some file) ((ty file src).templates (f.importedFamilies env file)) false (ty file src).names (f.declarationCodes {} file) = .ok loaded) (cache : Frames) :
    (cache.insert file loaded)[key]? = some p ↔ Prefer (Candidate f env ty key (file,src)) (cache[key]? = some ·) p := by
  by_cases self : file = key
  · subst file; simp [Candidate,Prefer,Scope.Empty,notDeclared,←prepare_iff,hit]
  · simp [Candidate,Prefer,Scope.Empty,self,HashMap.getElem?_insert]

private theorem skip {f : Files} (declared : f.declaredModule? file = some m) (cache : Frames) :
    cache[key]? = some p ↔ Prefer (Candidate f env ty key (file,src)) (cache[key]? = some ·) p := by
  by_cases self : file = key
  · subst file; simp [Candidate,Prefer,Scope.Empty,declared]
  · simp [Candidate,Prefer,Scope.Empty,self]

private theorem completed {f : Files} (loaded : f.availableFamilies = .ok env)
    (built : Vive.Source.bindStatements env (fun file => f.importedFamilies env file) imports
      (f.headerDrafts (expansions f env) scopes) = .ok cache) :
    Cached f env (choose f env scopes imports) cache := by
  unfold Vive.Source.bindStatements at built
  obtain ⟨cache,read,equation⟩ := bind_ok built
  cases Except.ok.inj equation
  simp only [Files.headerDrafts,expansions,Files.expansions,List.forIn_map] at read
  intro key val
  have run := Scope.iterate read (pick:=Candidate f env (choose f env scopes imports) key)
    (lookup:=fun s v => s[key]? = some v) (v:=val) (by
      rintro ⟨file,src⟩ frames after_ step
      dsimp only at step
      cases kind : f.declaredModule? file <;> simp only [kind] at step
      · obtain ⟨p,hit,step⟩ := bind_ok step
        cases Except.ok.inj step
        have inventory : f.availableFamilies.toOption.getD {} = env := by rw [loaded]; rfl
        have same : f.declarationCodes {} file (Thunk.mk fun _ => f.declarationIndex {} {} env) =
            f.declarationCodes {} file := by rw [inventory]
        rw [same] at hit
        let deps := f.importedFamilies env file
        let codes := f.declarationCodes {} file
        let names := scopes file
        let select := Vive.Source.statementRule? src deps (env.getD file {}) imports[file]?
        change Vive.Source.finishHeader file src deps names codes select
          (prepareFrame src (some file) deps false names codes) = .ok p at hit
        rw [replay] at hit
        exact ⟨_,rfl,fun _ => insert (ty:=choose f env scopes imports) kind hit frames⟩
      · cases Except.ok.inj step
        exact ⟨_,rfl,fun _ => skip kind frames⟩)
  exact run.trans (Scope.Search.no_initial (by simp [Scope.Empty]))

private theorem provided {files : Files}
    (read : files.readProviders calls symbol env (files.headerDrafts (expansions files env) scopes) = .ok p) :
    Provides files env p.headers := by
  unfold Files.readProviders at read
  obtain ⟨⟨pub,pending⟩,rows,h⟩ := bind_ok read
  cases Except.ok.inj h
  intro key
  simp only [Files.headerDrafts,expansions,Files.expansions,List.foldlM_map] at rows
  have setup := assign rows (name:=Prod.fst) (key:=key) (want:=env.getD key {})
    (seen:=fun s => s.1.headers[key]?.map FrameInterface.families) (by
      rintro ⟨file,src⟩ ⟨s,_⟩ after_ step
      dsimp only at step
      obtain ⟨_,_,step⟩ := bind_ok step
      cases Except.ok.inj step
      exact assigned (project:=FrameInterface.families) (value:=fun k => env.getD k {}) rfl)
  simpa using setup

private theorem imports_visible {files : Files} {plan : Vive.Source.HeaderPlan} {p : Vive.Source.HeaderProviders}
    (providers : Provides files env p.headers) (loaded : files.availableFamilies = .ok env)
    (public_ : plan.published = files.publishedTemplates env) :
    Visible files (plan.scopes.map Prod.fst) (p.imports files plan seed) := by
  intro key
  unfold Vive.Source.HeaderProviders.imports
  dsimp only
  apply assignPure (items:=plan.scopes) (name:=Prod.fst) (key:=key) (start:={})
    (seen:=fun table : Scope.Headers => table[key]?.map view) (by simp)
  rintro ⟨file,paths⟩ table
  apply assigned (project:=view) (value:=Scope.Visible files)
  rw [public_]
  exact imported (providers.aligned loaded) loaded

theorem bound {start : Files} (bind_ : start.bindFrameImports focus seed symbol types = .ok result) :
    ∃ f, start.bindFileNames = .ok f ∧
      ((callers f focus seed = [] ∧ result = f) ∨
       (callers f focus seed ≠ [] ∧ ∃ env, f.availableFamilies = .ok env ∧
          Cached f env (bindings f env focus seed types result.frameImports) result.preparedFrames ∧ Visible f (callers f focus seed) result.frameImports)) := by
  unfold Files.bindFrameImports at bind_
  obtain ⟨linked,names,h⟩ := bind_ok bind_
  unfold Files.bindHeaders at h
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
    obtain ⟨prepared,build,h⟩ := bind_ok h
    unfold Files.planHeaders at build
    obtain ⟨scopes,plan,ready⟩ := bind_ok build
    cases Except.ok.inj ready
    change plans linked env focus seed types = .ok scopes at plan
    obtain ⟨p,read,h⟩ := bind_ok h
    obtain ⟨frames,finished,h⟩ := bind_ok h
    cases Except.ok.inj h
    refine ⟨env,loaded,?_,?_⟩
    · unfold bindings
      rw [plan]
      exact completed loaded finished
    · let keys := callers linked focus seed
      let bindPath := fun file => (file,Vive.Source.importsFor linked.dependencies file)
      have proj : (keys.map bindPath).map Prod.fst = keys := by
        rw [List.map_map]
        exact List.map_id keys
      change Visible linked keys _
      rw [←proj]
      exact imports_visible (provided read) loaded rfl

end Loader

end ViveProofs.Parser.Family
