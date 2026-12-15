-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Binding
import Vive.Core.Result.Lists

/-! Binding file names and frame imports preserves the captured text and lexical scope. -/
namespace ViveProofs.Diagnostics.Captured
open Vive.Core

open Vive.Source
open Vive.Core.Result

def Named (before after_ : Files) :=
  after_.texts = before.texts ∧ after_.preparedFrames = before.preparedFrames ∧
    after_.aliases = before.aliases

theorem Named.refl (fs : Files) : Named fs fs := ⟨rfl,rfl,rfl⟩

def Installed (before after_ : Files) :=
  Named before after_ ∧ after_.dependencies = before.dependencies ∧ after_.sourceTexts = before.sourceTexts

theorem Installed.refl (fs : Files) : Installed fs fs := ⟨.refl fs,rfl,rfl⟩

/-- Publishing symbols can only replace the three declaration maps. -/
def Published (before after_ : Files) :=
  ∃ names exports units, after_ = {before with names, exports, moduleExports := units}

theorem exported (ok : Files.bindExports before own public_ complete = .ok out) :
    Published before out := by
  unfold Files.bindExports at ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := bind_ok ok
  dsimp only at ok
  split at ok <;> repeat' obtain ⟨_,_,ok⟩ := bind_ok ok
  all_goals exact ⟨_,_,_,(Except.ok.inj ok).symm⟩

open LocalNames (Members Inventory)

private theorem reserved (key : String) {xs : List α} {f : Symbols × Symbols → α → Symbols × Symbols}
    {m : Symbols × Symbols} (emit : α → Prop)
    (step : ∀ s a, key ∈ s.1 ∨ emit a → key ∈ (f s a).1)
    (found : key ∈ m.1 ∨ ∃ a ∈ xs, emit a) : key ∈ (xs.foldl f m).1 := by
  induction xs generalizing m with
  | nil => simpa using found
  | cons x xs rest =>
    apply rest
    rcases found with prior | ⟨a,mem,decl⟩
    · exact .inl (step _ _ (.inl prior))
    · rcases List.mem_cons.mp mem with rfl | later
      · exact .inl (step _ _ (.inr decl))
      · exact .inr ⟨a,later,decl⟩

/-- Selection reserves every input group, regardless of visibility or
    whether the file also declares a family. -/
theorem declared_input (files : Files) (d : Inventory)
    (named : (n,pub,row) ∈ d.inputs) :
    Vive.Surface.Frame.Logical.publicKey n ∈ (files.dataExports symbol path d).1.templates := by
  simp only [Files.dataExports,Std.HashMap.fold_eq_foldl_toList]
  refine reserved _ (fun _ => False) ?_ (.inl ?_)
  · rintro ⟨a,b⟩ ⟨k,v⟩ (mem|bad)
    · simp [mem]
    · contradiction
  · rw [← Array.foldl_toList]
    refine reserved _ (fun r => r.1 = n) ?_ (.inr ⟨(n,pub,row),Array.mem_toList.mpr named,rfl⟩)
    rintro ⟨a,b⟩ ⟨k,v,h⟩ (mem|rfl)
    · simp [mem]
    · simp

/-- No selected import in a successfully prepared scope hides an input declaration. -/
theorem selected_input (files : Files)
    (ok : files.headerScopes sources types templates issued codes = .ok headers) :
    ∀ src ∈ sources, ∀ d ∈ (files.importPlan.scopes.getD src.file {}).selected.toList,
      (files.names.getD src.file {}).own.templates.contains (Vive.Surface.Frame.Logical.publicKey d.local_) = false := by
  unfold Files.headerScopes at ok
  obtain ⟨_,read,_⟩ := bind_ok ok
  refine each read ?_
  intro src state ack got
  dsimp only at got
  split at got
  · rename_i empty
    cases Except.ok.inj got
    exact ⟨⟨_,rfl⟩,fun _ _ => Std.HashMap.contains_of_isEmpty empty⟩
  simp only [pure_bind] at got
  obtain ⟨_,checks,got⟩ := bind_ok got
  constructor
  · repeat' first
    | exact ⟨_,(Except.ok.inj got).symm⟩
    | split at got
    | obtain ⟨p,_,got⟩ := bind_ok got
  · rw [← Array.forIn_toList] at checks
    refine each checks ?_
    intro d _ b step
    split at step
    · contradiction
    rename_i absent
    cases Except.ok.inj step
    exact ⟨⟨_,rfl⟩,by simpa using absent⟩

private def withoutSites (rows : Members) : Members :=
  rows.map fun r => (r.1,r.2.1,⟨Rows.Cursor.row {} "",Nat.le_refl _,rfl⟩)

private theorem withoutSites_eq {a b : Members} (same : a.isEqv b fun m n => m.1 == n.1 && m.2.1 == n.2.1) :
    withoutSites a = withoutSites b := by
  obtain ⟨size,eq⟩ := Array.isEqv_iff_rel.mp same
  unfold withoutSites
  apply Array.ext (by simpa using size)
  intro i h _
  have at_ := eq i (by simpa using h)
  simp only [Bool.and_eq_true,beq_iff_eq] at at_
  simp only [Array.getElem_map,at_.1,at_.2]

private def symbols (d : Inventory) : Inventory :=
  {frames := d.frames,nominal := withoutSites d.nominal,codes := withoutSites d.codes,
   tables := withoutSites d.tables,inputs := withoutSites d.inputs}

private theorem export_symbols (files : Files) (d : Inventory) :
    files.dataExports symbol path (symbols d) = files.dataExports symbol path d := by
  simp only [Files.dataExports,symbols,withoutSites,Array.foldl_map]

/-- Physical rows and issuer sites can change without changing an export or its visibility. -/
theorem same_bindings (files : Files) {a b : Inventory} (same : a.sameNames b) :
    files.dataExports symbol path a = files.dataExports symbol path b := by
  simp only [Inventory.sameNames,Bool.and_eq_true] at same
  obtain ⟨⟨⟨⟨fs,ns⟩,cs⟩,ts⟩,ps⟩ := same
  have equal : symbols a = symbols b := by simp only [symbols,eq_of_beq fs,withoutSites_eq ns,withoutSites_eq cs,withoutSites_eq ts,withoutSites_eq ps]
  rw [←export_symbols files a,equal,export_symbols]

theorem published_data (ok : Files.bindData before symbol updates = .ok out) : Published before out := by
  simp only [Files.bindData,pure_bind] at ok
  split at ok
  · cases Except.ok.inj ok
    exact ⟨_,_,_,rfl⟩
  obtain ⟨_,_,ok⟩ := bind_ok ok
  exact exported ok

theorem installed (ok : Files.bindFileNames start symbol = .ok out) : Installed start out := by
  simp only [Files.bindFileNames,pure_bind] at ok
  split at ok
  · cases ok; exact .refl _
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,_,rfl⟩ := published_data ok
  exact ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩

theorem named (ok : Files.bindFileNames start symbol = .ok out) : Named start out := (installed ok).1

theorem Published.refl (fs : Files) : Published fs fs := ⟨_,_,_,rfl⟩

theorem Published.trans (one : Published a b) (two : Published b c) : Published a c := by
  obtain ⟨_,_,_,rfl⟩ := one
  obtain ⟨_,_,_,rfl⟩ := two
  exact ⟨_,_,_,rfl⟩

theorem grouped (files : Files) (plans group symbol changes) :
    Published files (files.bindGroup plans group symbol changes) := ⟨_,_,_,rfl⟩

/-- Dependency components commit their generated names in order. -/
theorem generated (ok : Files.expandHeaders start templates codes symbol = .ok out) :
    Published start out.files := by
  unfold Files.expandHeaders at ok
  dsimp only at ok
  split at ok
  · cases Except.ok.inj ok; exact .refl _
  obtain ⟨⟨fs,_,cat,_,prepared,_⟩,run,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  refine forIn_inv run (fun x => Published start x.1) (.refl _) ?_
  rintro group _ ⟨prev,gen,idx,issued,known,refresh⟩ b kept step
  let plans := Thunk.mk fun _ => start.importPlan.byBatch start.importOrder
  have fresh := kept.trans (grouped prev plans group symbol #[])
  dsimp only at step
  split at step
  all_goals
    simp only [pure_bind] at step
    obtain ⟨⟨changes,_⟩,_,step⟩ := bind_ok step
    split at step
    · cases Except.ok.inj step; assumption
    obtain ⟨⟨_,_,updated⟩,_,step⟩ := bind_ok step
    dsimp only at step
    split at step
    · split at step
      · cases Except.ok.inj step
        apply Published.trans _ (grouped _ plans group symbol updated)
        assumption
      · obtain ⟨_,export_,step⟩ := bind_ok step
        cases Except.ok.inj step
        exact Published.trans (by assumption) (published_data export_)
    · cases Except.ok.inj step; assumption

theorem planned (ok : Files.planHeaders start callers templates codes types symbol = .ok plan) :
    Published start plan.files := by
  unfold Files.planHeaders at ok
  obtain ⟨_,gen,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  exact generated gen

theorem composed (ok : HeaderProviders.compose providers start = .ok out) :
    ∃ names, out = {start with names} := by
  unfold HeaderProviders.compose at ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  exact ⟨_,(Except.ok.inj ok).symm⟩

private theorem choice {cond : Prop} [Decidable cond] {l r : Except String α}
    (ok : (if cond then l else r) = .ok v) : l = .ok v ∨ r = .ok v := by split at ok <;> simp [ok]

/-- Names either survive the fast path or resolve against the providers
    read from the planned sources, including explicit procedure imports. -/
def Resolved (start out : Files) (calls : Vive.Surface.Frame.Callables)
    (symbol : FileSymbols) (types : String → Vive.Surface.Frame.TypeNames)
    (codes : Vive.Surface.Frame.Codes) (templates : Vive.Surface.Frame.DeclarationFamilies) :=
  out = start ∨ ∃ callers plan providers lexical final_,
    start.planHeaders callers templates codes types symbol = .ok plan ∧
    plan.files.readProviders (({} : Vive.Surface.Frame.Callables).publish calls)
      symbol plan.sources plan.bindings = .ok providers ∧
    plan.files.bindExports providers.own providers.public_ (some providers.calls.bindAliases) = .ok lexical ∧
    providers.compose lexical = .ok final_ ∧ out.names = final_.names

private theorem headers (ok : Files.bindHeaders start focus calls symbol types codes templates retain = .ok out) :
    Resolved start out calls symbol types codes templates ∧ out.texts = start.texts ∧
      out.dependencies = start.dependencies ∧ out.aliases = start.aliases ∧ out.sourceTexts = start.sourceTexts := by
  unfold Files.bindHeaders at ok
  rcases choice ok with done | ok
  · cases Except.ok.inj done; exact ⟨.inl rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨plan,prepare,ok⟩ := bind_ok ok
  obtain ⟨providers,read_,ok⟩ := bind_ok ok
  obtain ⟨lexical,publish,ok⟩ := bind_ok ok
  obtain ⟨final_,link,ok⟩ := bind_ok ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  refine ⟨.inr ⟨_,plan,providers,lexical,final_,prepare,read_,publish,link,rfl⟩,?_⟩
  obtain ⟨_,rfl⟩ := composed link
  obtain ⟨_,_,_,rfl⟩ := exported publish
  obtain ⟨_,_,_,eq⟩ := planned prepare
  change plan.files.texts = start.texts ∧ plan.files.dependencies = start.dependencies ∧
    plan.files.aliases = start.aliases ∧ plan.files.sourceTexts = start.sourceTexts
  rw [eq]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem bound_headers (ok : Files.bindHeaders start focus calls symbol types codes templates retain = .ok out) :
    Resolved start out calls symbol types codes templates ∧ out.texts = start.texts ∧
      out.dependencies = start.dependencies ∧ out.aliases = start.aliases := by
  obtain ⟨names,text,deps,aliases,_⟩ := headers ok
  exact ⟨names,text,deps,aliases⟩

theorem bound_source (ok : Files.bindFrameImports start focus calls symbol types codes templates retain = .ok out) :
    out.sourceTexts = start.sourceTexts := by
  unfold Files.bindFrameImports at ok
  obtain ⟨_,names,ok⟩ := bind_ok ok
  exact (headers ok).2.2.2.2.trans (installed names).2.2

theorem bound_scope (ok : Files.bindFrameImports start focus calls symbol types codes templates retain = .ok out) :
    let symbols := start.symbolsFor symbol
    ∃ linked, start.bindFileNames symbols = .ok linked ∧ Resolved linked out calls symbols types codes templates ∧
      out.texts = start.texts ∧ out.dependencies = start.dependencies ∧ out.aliases = start.aliases := by
  unfold Files.bindFrameImports at ok
  obtain ⟨linked,names,ok⟩ := bind_ok ok
  obtain ⟨symbols,text,deps,aliases⟩ := bound_headers ok
  have scope := installed names
  exact ⟨linked,names,symbols,text.trans scope.1.1,deps.trans scope.2.1,aliases.trans scope.1.2.2⟩

theorem bound (ok : Files.bindFrameImports start focus calls symbol types codes templates retain = .ok out) :
    out.texts = start.texts := by
  obtain ⟨_,_,_,same,_⟩ := bound_scope ok
  exact same

end ViveProofs.Diagnostics.Captured
