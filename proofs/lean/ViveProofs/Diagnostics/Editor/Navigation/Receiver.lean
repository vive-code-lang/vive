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

/-- A projected member is still a token on the rendered row. The lookup name
    is either the lowered key or an alias for that key in this file. -/
def MethodLink (i : Index) (line : Nat) (target : String) (p : Pos) (s : Symbol) :=
  ∃ t ∈ i.doc.row line, i.doc.start t = p ∧
    ∃ (name : String) (source : Symbol), MethodTarget i name target ∧
      i.callee? p name = some source ∧ s = {source with name}

theorem method_link (selected : i.methodAt? n col key i.methodAliases = some (p,s)) :
    MethodLink i n key p s := by
  unfold Index.methodAt? at selected
  simp only [bind,Option.bind_eq_some] at selected
  obtain ⟨pos,_,_,_,parsed,_,_,_,token,site,_,_,target,lookup,equal⟩ := selected
  cases Option.some.inj equal
  exact ⟨token,Array.mem_of_getElem? site,rfl,_,target,method_name _ _,lookup,rfl⟩

/-- A private worker with one action at its header and a single
    successful return. -/
def EditAction (d : Vive.Source.Declaration) (key : String) (action : Vive.Source.Line) :=
  ∃ p, d.procedure = some p ∧ Vive.Source.Targets.name p.name = key ∧
    d.header.words.head? = some "private" ∧ d.body.size = 2 ∧ d.body[0]! = action ∧
    action.number = d.header.number ∧ action.column = d.header.column ∧ action.file = d.header.file ∧
    d.body[1]!.words = ["return","ok"]

private theorem edit_action (hit : editAction? d = some (worker,action)) : EditAction d worker action := by
  unfold editAction? at hit
  simp only [bind,Option.bind_eq_some] at hit
  obtain ⟨_,size,p,proc,_,site,eq⟩ := hit
  cases Option.some.inj eq
  simp_all [EditAction,guard]

/-- The selected key is a sole emitted target. Each intervening edit
    calls exactly the worker whose action supplies the next target. -/
inductive EmittedTarget (unit : Vive.Source.Module) : Vive.Source.Line → String → Prop where
  | direct (one : Vive.Source.Targets.ofInstruction line.content = [key]) : EmittedTarget unit line key
  | edit (verb : line.content matches .text ("edit.call" :: _))
      (one : Vive.Source.Targets.ofInstruction line.content = [worker])
      (decl : d ∈ unit.declarations) (body : EditAction d worker action)
      (next : EmittedTarget unit action key) : EmittedTarget unit line key

private def Edits (unit : Vive.Source.Module) (names : Vive.Source.Symbols) :=
  ∀ worker key, names[worker]? = some key →
    ∃ d ∈ unit.declarations, ∃ action, EditAction d worker action ∧ EmittedTarget unit action key

private theorem call_target (hit : callTarget? line editors = some key) (known : Edits unit editors.get) :
    EmittedTarget unit line key := by
  unfold callTarget? at hit
  split at hit <;> try contradiction
  next raw one =>
    split at hit
    · rename_i verb
      simp [Std.HashMap.getD_eq_getD_getElem?] at hit
      cases found : editors.get[raw]? <;> simp only [found,Option.getD] at hit
      · exact .direct (hit ▸ one)
      · obtain ⟨d,member,action,shape,next⟩ := known _ _ found
        exact .edit (by simp [verb]) one member shape (hit ▸ next)
    · exact .direct (Option.some.inj hit ▸ one)

private theorem edit_targets (unit : Vive.Source.Module) : Edits unit (editTargets unit) := by
  unfold editTargets
  apply Array.foldl_induction (fun _ => Edits unit)
  · simp [Edits]
  · intro i m valid
    simp only [Id.run]
    split <;> try exact valid
    next name action shape =>
      split <;> try exact valid
      next target chosen =>
        intro worker key hit
        simp only [pure,Std.HashMap.getElem?_insert] at hit
        split at hit
        · rename_i same
          cases beq_iff_eq.mp same
          cases Option.some.inj hit
          exact ⟨_,Array.getElem_mem _,_,edit_action shape,call_target chosen valid⟩
        · exact valid _ _ hit

def Receiver (i : Index) (u : Vive.Source.Module) (line : Vive.Source.Line) (p : Pos) (s : Symbol) : Prop :=
  ∃ key, EmittedTarget u line key ∧ MethodLink i line.number key p s

def Lowered (i : Index) (units : List Vive.Source.Module) (file : String) (p : Pos) (sym : Symbol) :=
  ∃ u ∈ units, ∃ d ∈ u.declarations, d.procedure.isSome ∧ d.header.file = some file ∧
    ∃ line ∈ d.body, Receiver i u line p sym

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
    next target actual =>
      split at got
      · split at got <;> exact .inl got
      · split at got <;> try exact .inl got
        next point entry link =>
          rcases inserted got with old | ⟨rfl,rfl⟩
          · exact .inl old
          · exact .inr ⟨u,hu,d,Array.mem_toList.mp hd,current.1,current.2,line,
              Array.mem_toList.mp hl,target,call_target actual (edit_targets u),method_link link⟩

private abbrev Targets := Std.HashMap BodyKey (Std.HashMap (Nat × Nat) String)

def workerTarget (t : Targets) (worker : BodyKey) (site : Nat × Nat) :=
  (t[worker]?).bind (·[site]?)

private theorem selected_call (t : Targets) (worker name : BodyKey) (key dest : String) (site at_ : Nat × Nat)
    (hit : workerTarget (t.alter name fun prior => some ((prior.getD {}).insert at_ dest)) worker site = some key) :
    workerTarget t worker site = some key ∨ (name = worker ∧ at_ = site ∧ dest = key) := by
  unfold workerTarget at hit
  rw [Std.HashMap.getElem?_alter] at hit
  split at hit
  · rename_i eq
    cases beq_iff_eq.mp eq
    change ((t[worker]?.getD {}).insert at_ dest)[site]? = some key at hit
    rw [Std.HashMap.getElem?_insert] at hit
    split at hit
    · rename_i same
      exact .inr ⟨rfl,beq_iff_eq.mp same,Option.some.inj hit⟩
    · left
      cases prior : t[worker]? <;> simp_all [workerTarget]
  · exact .inl hit

/-- A worker has a procedure header in the selected file and a lowered
    instruction on the selected row leading to this target. -/
def WorkerCall (i : Index) (units : List Vive.Source.Module) (file : String) (visible : String → String)
    (worker : BodyKey) (site : Nat × Nat) (key : String) : Prop :=
  ∃ u ∈ units, ∃ d ∈ u.declarations, d.procedure.isSome ∧ d.header.file = some file ∧
    i.templates.get.contains d.header.number ∧ (u.file.getD file,visible (d.sourceName?.getD (Vive.Source.Targets.name d.procedure.get!.name))) = worker ∧
    ∃ line ∈ d.body, line.number = site.1 ∧ EmittedTarget u line key

theorem worker_site (i : Index)
    (hit : workerTarget (i.bodyUses units file namespaces visible).lowered.get.calls worker site = some key) :
    workerTarget i.lowered.get.calls worker site = some key ∨ WorkerCall i units file visible worker site key := by
  let present := fun (sites : BodySites) => workerTarget sites.calls worker site = some key
  revert hit
  unfold Index.bodyUses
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
    next target actual =>
      split at got
      · rename_i generated
        split at got <;> try exact .inl got
        rcases selected_call _ _ _ _ _ _ _ got with old | ⟨same,rfl,rfl⟩
        · exact .inl old
        · exact .inr ⟨u,hu,d,Array.mem_toList.mp hd,current.1,current.2,generated,same,
            line,Array.mem_toList.mp hl,rfl,call_target actual (edit_targets u)⟩
      · split at got <;> exact .inl got

/-- Both editor entry paths start with empty lowered sites and retain
    the file scope in which the receiver targets were named. -/
def BodyOrigin (idx : Index) (doc : Document) (units : List Vive.Source.Module)
    (file : String) (visible : String → String) : Prop :=
  ∃ (i : Index) (ns : Bool), i.doc = doc ∧ i.lowered.get = {} ∧ i.calls.fileScope = idx.calls.fileScope ∧
    idx.lowered.get = (i.bodyUses units file ns visible).lowered.get

theorem BodyOrigin.receiver (source : BodyOrigin idx doc units file visible) (hit : idx.methodSites[p]? = some s) :
    ∃ i, i.doc = doc ∧ Lowered i units file p s := by
  obtain ⟨i,ns,page,empty,_,sites⟩ := source
  rw [Index.methodSites,sites,←Index.methodSites] at hit
  rcases receiver_site hit with old | emitted
  · simp [Index.methodSites,empty] at old
  · exact ⟨i,page,emitted⟩

theorem BodyOrigin.worker_method (source : BodyOrigin idx doc units file visible) (shown : Index)
    (aliases : shown.calls.fileScope = idx.calls.fileScope)
    (hit : workerTarget idx.lowered.get.calls worker site = some key)
    (link : shown.methodAt? site.1 site.2 key idx.lowered.get.aliases = some (p,s)) :
    (∃ i, i.doc = doc ∧ WorkerCall i units file visible worker site key) ∧ MethodLink shown site.1 key p s := by
  obtain ⟨i,ns,page,empty,scope,sites⟩ := source
  rw [sites] at hit link
  rcases worker_site i hit with prior | emitted
  · simp [workerTarget,empty] at prior
  · have eq : (i.bodyUses units file ns visible).lowered.get.aliases = shown.methodAliases := by
      change i.methodAliases = shown.methodAliases
      simp only [Index.methodAliases,aliases,scope]
    rw [eq] at link
    exact ⟨⟨i,page,emitted⟩,method_link link⟩

theorem BodyOrigin.rendered_worker (source : BodyOrigin idx doc units file visible)
    (hit : ((idx.lowered.get.calls[worker]?).elim {} ({idx with doc := rendered} : Index).workerMethods)[p]? = some sym) :
    ∃ i site key, i.doc = doc ∧ WorkerCall i units file visible worker site key ∧
      MethodLink {idx with doc := rendered} site.1 key p sym := by
  cases group : idx.lowered.get.calls[worker]?
  · simp [group] at hit
  simp only [group,Option.elim_some] at hit
  revert hit
  unfold Index.workerMethods
  index_loops
  intro hit
  suffices (∅ : Std.HashMap Pos Symbol)[p]? = some sym ∨ _ from this.resolve_left (by simp)
  apply origin (fun m : Std.HashMap Pos Symbol => m[p]? = some sym) hit
  intro ⟨site,key⟩ listed found got
  simp only [Id.run] at got
  split at got <;> try exact .inl got
  next point entry link =>
    rcases inserted got with old | ⟨rfl,rfl⟩
    · exact .inl old
    · have mem := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp listed
      have target : workerTarget idx.lowered.get.calls worker site = some key := by
        simp [workerTarget,group,mem]
      obtain ⟨⟨i,page,call⟩,token⟩ := source.worker_method {idx with doc := rendered} rfl target link
      exact .inr ⟨i,site,key,page,call,token⟩

/-- The lexical name table belongs to an emitted procedure of this file. -/
def LexicalTable (units : List Vive.Source.Module) (file : String) (visible : String → String)
    (worker : BodyKey) (entries : List Vive.Source.ScopedPlace) :=
  ∃ u ∈ units, ∃ d ∈ u.declarations, ∃ p, d.procedure = some p ∧ d.header.file = some file ∧
    (u.file.getD file,visible (d.sourceName?.getD (Vive.Source.Targets.name p.name))) = worker ∧ d.scopedPlaces? = some entries

private theorem places (i : Index)
    (hit : (i.bodyUses units file ns visible).lowered.get.places[worker]? = some entries) :
    i.lowered.get.places[worker]? = some entries ∨ LexicalTable units file visible worker entries := by
  let present := fun (sites : BodySites) => sites.places[worker]? = some entries
  revert hit
  unfold Index.bodyUses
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
    have found := (origin present (Q := False) seen (by
      intro line _ state same
      simp only [Id.run,present] at same
      split at same <;> try exact .inl same
      split at same <;> split at same <;> exact .inl same)).resolve_right id
    unfold present at found
    cases saved : d.scopedPlaces?
    · simpa only [saved,Option.elim_none] using (Or.inl found)
    · simp only [saved,Option.elim_some,Std.HashMap.getElem?_insert] at found
      split at found
      · rename_i same
        cases Option.some.inj found
        cases proc : d.procedure
        · simp [proc] at current
        · exact .inr ⟨u,hu,d,Array.mem_toList.mp hd,_,proc,current.2,by simpa [proc] using same,saved⟩
      · exact .inl found

theorem BodyOrigin.lexical_table (source : BodyOrigin idx doc units file visible)
    (hit : idx.lowered.get.places[worker]? = some entries) :
    LexicalTable units file visible worker entries := by
  obtain ⟨i,_,_,empty,_,sites⟩ := source
  rw [sites] at hit
  rcases places i hit with old | declared
  · simp [empty] at old
  · exact declared

theorem worker_body (hit : (workerBodies ps).get[(issuer,slot)]? = some p) :
    p ∈ ps ∧ p.sourceName = slot ∧ p.origin = issuer := by
  change (Vive.Analysis.Associations.indexBy (fun q : Vive.Core.Proc => (q.origin,q.sourceName)) id ps)[(issuer,slot)]? = some p at hit
  rw [Vive.Analysis.Associations.lookup_indexBy,Option.map_id] at hit
  have chosen := List.find?_some hit
  have key := Prod.mk.inj (beq_iff_eq.mp chosen)
  exact ⟨List.mem_of_find?_eq_some hit,key.2,key.1⟩

/-- The issuing procedure carries the frame. The lifted declaration
    in the same module supplies its source file. -/
def FragmentWorker (units : List Vive.Source.Module) (file : String) (visible : String → String)
    (worker : BodyKey) (x : Vive.Source.ScopedPlace) :=
  ∃ u ∈ units, ∃ d ∈ u.declarations, ∃ p entries, d.procedure = some p ∧
    (u.file.getD file,visible (d.sourceName?.getD (Vive.Source.Targets.name p.name))) = worker ∧
    d.scopedPlaces? = some entries ∧ x ∈ entries ∧ x.call?.isSome ∧ Vive.Identifier.privateName x.name ∧
    ∃ child ∈ u.declarations, child.header.file = some file ∧
      (child.procedure.map fun q => visible (child.sourceName?.getD (Vive.Source.Targets.name q.name))) = some x.slot

theorem BodyOrigin.fragment_worker (source : BodyOrigin idx doc units file visible)
    (hit : idx.lowered.get.fragments.get[worker]? = some entries) (selected : x ∈ entries) :
    FragmentWorker units file visible worker x := by
  obtain ⟨i,_,_,_,_,sites⟩ := source
  rw [sites] at hit
  change (fragmentPlaces units file visible)[worker]? = some entries at hit
  let present := fun (m : Std.HashMap BodyKey (List Vive.Source.ScopedPlace)) => m[worker]? = some entries
  revert hit
  unfold fragmentPlaces
  index_loops
  intro hit
  suffices present ∅ ∨ _ from this.resolve_left (by simp [present])
  apply origin present hit
  intro u hu acc after
  apply origin present after
  intro d hd m seen
  simp only [Id.run] at seen
  split at seen <;> try exact .inl seen
  next xs raw =>
    split at seen <;> try exact .inl seen
    next p declared =>
      split at seen <;> try exact .inl seen
      simp only [present,ForInStep.value,Std.HashMap.getElem?_insert] at seen
      split at seen <;> try exact .inl seen
      rename_i same
      rw [← Option.some.inj seen] at selected
      obtain ⟨member,active⟩ := List.mem_filter.mp selected
      simp only [Bool.and_eq_true] at active
      let key := fun d : Vive.Source.Declaration => d.procedure.map
        fun q => visible (d.sourceName?.getD (Vive.Source.Targets.name q.name))
      have own := active.2
      change ((Vive.Analysis.Associations.indexBy key id u.declarations.toList)[some x.slot]?).any
        (·.header.file == some file) at own
      rw [Vive.Analysis.Associations.lookup_indexBy,Option.map_id] at own
      cases found : u.declarations.toList.find? (fun d => key d == some x.slot)
      · simp [found] at own
      · rename_i child
        have matched := List.find?_some found
        exact .inr ⟨u,hu,d,Array.mem_toList.mp hd,p,xs,declared,beq_iff_eq.mp same,raw,member,active.1.1,active.1.2,
          child,Array.mem_toList.mp (List.mem_of_find?_eq_some found),by simpa [found] using own,beq_iff_eq.mp matched⟩

theorem BodyOrigin.worker_keyword (source : BodyOrigin idx doc units file visible)
    (hit : idx.lowered.get.workerHeaders.get[line]? = some (column,last)) :
    ∃ worker x frame, ((∃ entries, LexicalTable units file visible worker entries ∧
      x ∈ entries ∧ ¬ Vive.Identifier.privateName x.name) ∨ FragmentWorker units file visible worker x) ∧
      x.call? = some ((line,column),frame) ∧ x.start.1 = last := by
  have eq : idx.lowered.get.workerHeaders.get = workerKeywords idx.lowered.get.places idx.lowered.get.fragments.get := by
    obtain ⟨i,ns,_,_,_,sites⟩ := source
    rw [sites]
    rfl
  rw [eq] at hit
  let present := fun (m : Std.HashMap Nat (Nat × Nat)) => m[line]? = some (column,last)
  revert hit
  unfold workerKeywords
  index_loops
  intro hit
  suffices present ∅ ∨ _ from this.resolve_left (by simp [present])
  apply origin present hit
  intro ⟨issued,table⟩ kind acc got
  apply origin present got
  intro ⟨worker,entries⟩ listed sites found
  apply origin present found
  intro x hx m got
  simp only [Id.run] at got
  split at got <;> try exact .inl got
  next n c frame active =>
    split at got <;> try exact .inl got
    rename_i keep
    simp only [present,ForInStep.value,Std.HashMap.getElem?_insert] at got
    split at got <;> try exact .inl got
    rename_i same
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj got)
    cases beq_iff_eq.mp same
    refine .inr ⟨worker,x,frame,?_,active,rfl⟩
    have original := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp listed
    simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with local_ | fragment
    · cases local_
      exact .inl ⟨entries,source.lexical_table original,hx,by simpa using keep⟩
    · cases fragment
      exact .inr (source.fragment_worker original hx)

theorem image_sites :
    BodyOrigin (Project.index doc spec img deps a) doc a.modules
      (Project.documentKey spec.request doc.path) Vive.Identifier.short := by
  obtain ⟨idx,ps,prefixes,labels,inputs,start,done_⟩ := State.frame_setup (spec := spec) (img := img) (deps := deps) (a := a) doc
  rw [done_]
  exact ⟨Project.privateHeaders idx img,!prefixes.isEmpty,
    congrArg (fun e => e.1.doc) start,congrArg Prod.snd start,rfl,rfl⟩

theorem image_receiver (hit : (Project.index doc spec img deps a).methodSites[p]? = some s) :
    ∃ i, i.doc = doc ∧ Lowered i a.modules
      (Project.documentKey spec.request doc.path) p s :=
  image_sites.receiver hit

private theorem from_frames (i : Index) (page : i.doc = doc) (empty : i.lowered.get = {}) :
    BodyOrigin (({i.bodyUses units doc.path ns with sites := labels,supplied := inputs} : Index).frames ps prefixes) doc units doc.path id :=
  ⟨i,ns,page,empty,rfl,rfl⟩

private theorem failed_sites (i : Index) :
    BodyOrigin {i with error := err} doc units file visible = BodyOrigin i doc units file visible := rfl

open Returned

/-- When loading or collecting declarations fails, no lowered site exists. -/
theorem physical_sites (run : Returned (Vive.Editor.physical doc files library?) u idx v) :
    idx.lowered.get = {} ∨ ∃ providers after data next modules,
      Returned (Vive.Surface.ModuleGraph.providerPaths library?.toList files) u providers after ∧
      Returned (Vive.Source.loadEntry doc.path files.toList providers) after data next ∧
      data.modules = .ok modules ∧ BodyOrigin idx doc modules doc.path id := by
  unfold Vive.Editor.physical at run
  obtain ⟨providers,after,paths,run⟩ := then_.mp run
  obtain ⟨data,next,read,run⟩ := then_.mp run
  simp only [proceed] at run
  obtain ⟨calls,_,_,run⟩ := then_.mp run
  split at run
  · exact .inl (by rw [←(given.mp run).1]; rfl)
  split at run
  · exact .inl (by rw [←(given.mp run).1]; rfl)
  split at run <;>
    refine .inr ⟨providers,after,data,next,_,paths,read,by assumption,?_⟩
  all_goals
    rw [←(given.mp run).1]
    try rw [failed_sites]
    apply from_frames
    · simp only [State.types,State.headers]
    · rfl

theorem physical_receiver (run : Returned (Vive.Editor.physical doc files library?) u idx v)
    (hit : idx.methodSites[p]? = some sym) :
    ∃ providers after data next modules i,
      Returned (Vive.Surface.ModuleGraph.providerPaths library?.toList files) u providers after ∧
      Returned (Vive.Source.loadEntry doc.path files.toList providers) after data next ∧
      data.modules = .ok modules ∧ i.doc = doc ∧ Lowered i modules doc.path p sym := by
  rcases physical_sites run with none_ | ⟨providers,after,data,next,modules,paths,read,parsed,source⟩
  · simp [Index.methodSites,none_] at hit
  · obtain ⟨i,page,emitted⟩ := source.receiver hit
    exact ⟨providers,after,data,next,modules,i,paths,read,parsed,page,emitted⟩

end ViveProofs.Diagnostics.Editor.Navigation
