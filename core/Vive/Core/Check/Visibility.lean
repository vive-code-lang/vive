-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result.Lists
import Vive.Core.Result.Location
import Vive.Core.Check.Provenance
import Vive.Core.SourceScope.Visibility

/-! Source scopes at admission. The source interface sees the defining
module and public imports. The call scope additionally publishes generated
worker names and explicitly linked aliases for split and edit operations. -/
namespace Vive.Core.Admission
open ProcedureScope Result
open ExclusiveSlices (callScope)

private abbrev PublicMap := Std.HashMap String Proc

private theorem lookup_fold (xs : List α) (name : α → String) (put : PublicMap → α → PublicMap)
    {n : String} (outside : n ∉ xs.map name)
    (step : ∀ m x, name x ≠ n → (put m x)[n]? = m[n]?) (initial : PublicMap) :
    (xs.foldl put initial)[n]? = initial[n]? := by
  induction xs generalizing initial with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at outside
    exact (ih outside.2 (put initial x)).trans (step _ _ (Ne.symm outside.1))

def publishedNames (workers : List Proc) (a : Option ExclusiveSlices.Authored) :=
  workers.map Proc.name ++ ((a.map (·.importedNames)).getD []).map Prod.fst

private theorem publications (outside : n ∉ publishedNames workers a) :
    (callScope scope imports workers a).publics[n]? = scope.publics[n]? := by
  simp only [publishedNames,List.mem_append,not_or] at outside
  unfold callScope
  dsimp only
  rw [lookup_fold _ _ _ outside.2,lookup_fold _ _ _ outside.1]
  · intro m d diff
    simp [Std.HashMap.getElem?_insert,diff]
  · intro m x diff
    obtain ⟨alias,target⟩ := x
    dsimp only at diff ⊢
    cases h : (procIndex imports).get.val target <;> simp [Std.HashMap.getElem?_insert,diff]

theorem scope_lookup (scope : ProcedureScope) :
    scope.resolve origin name kind = .ok q ↔ scope.locals[(origin,name)]? = some q ∨
      scope.locals[(origin,name)]? = none ∧ scope.publics[name]? = some q := by
  simp only [ProcedureScope.resolve,pure_bind]
  cases scope.locals[(origin,name)]? <;> cases scope.publics[name]? <;> simp [pure,Except.pure]
  split <;> simp [Bind.bind,Except.bind,throw,MonadExceptOf.throw]

theorem callScope_resolve (outside : n ∉ publishedNames workers a) :
    (callScope scope imports workers a).resolve origin n kind = .ok q ↔ scope.resolve origin n kind = .ok q := by
  rw [scope_lookup,scope_lookup,publications outside]
  rfl

abbrev headers (imports : Imports) := imports.members.map Member.signature

/-- Publication resolves the optional callback and byte mapper. -/
structure Publication (src dst : Proc) : Prop where
  decl : dst = {src with callback := dst.callback, byteMap := dst.byteMap}
  callback : src.callback = none → dst.callback = none
  mapper : ∀ spec, dst.byteMap = some spec → ∃ old, src.byteMap = some old ∧ spec = {old with mapper := spec.mapper}

/-- A concrete callable with the given effective name. -/
def ConcreteName (n : String) (ps : List Proc) := ∃ d ∈ ps, d.name = n ∧ d.params = []

/-- Publication maintains the frame while resolving its callback and mapper. -/
def Preserved (src dst : Proc) := dst = {src with callback := dst.callback, byteMap := dst.byteMap}

theorem publication (made : bindBody scope d = .ok out) : Publication d out := by
  unfold bindBody at made
  repeat' first | obtain ⟨_,_,made⟩ := bind_ok made | split at made
  all_goals cases made
  all_goals refine ⟨rfl,?_,?_⟩
  all_goals try
    intro spec mapped
    first
    | exact ⟨spec,mapped,rfl⟩
    | cases Option.some.inj mapped; exact ⟨_,by assumption,rfl⟩
  all_goals
    intro absent
    first
    | exact absent
    | have no {x : String × List Ty} (present : d.callback = some x) : False := by rw [absent] at present; cases present
      exact (no (by assumption)).elim

/-- A grant on a provider selects a private worker in that file. -/
theorem callback_issued {scope : ProcedureScope} {d out : Proc}
    (grant : d.callbackIssuer? = some file) (input : d.callback = some (name,ts))
    (pub : bindBody scope d = .ok out) :
    ∃ q : Proc, scope.resolveAt d.origin (some file) name = .ok q ∧
      q.origin = file ∧ q.isPrivate ∧ out.callback.map Prod.fst = some q.name := by
  simp only [bindBody,input,grant,ProcedureScope.resolveBinding] at pub
  obtain ⟨q,site,pub⟩ := bind_ok pub
  have hit := Check.atSource_ok site
  obtain ⟨owner,priv,_⟩ := ProcedureScope.resolveAt_private hit
  repeat' first | obtain ⟨_,_,pub⟩ := bind_ok pub | split at pub | contradiction
  all_goals cases pub; exact ⟨q,hit,owner,priv,rfl⟩

theorem mapper_issued {scope : ProcedureScope} {d out : Proc}
    (no : d.callback = none) (input : d.byteMap = some spec) (grant : spec.issuer? = some file)
    (pub : bindBody scope d = .ok out) :
    ∃ q : Proc, scope.resolveAt d.origin (some file) spec.mapper = .ok q ∧
      q.origin = file ∧ q.isPrivate ∧ out.byteMap = some {spec with mapper := q.name} := by
  simp only [bindBody,no,input] at pub
  obtain ⟨q,site,pub⟩ := bind_ok pub
  simp only [grant,ProcedureScope.resolveBinding] at site
  have hit := Check.atSource_ok site
  obtain ⟨owner,priv,_⟩ := ProcedureScope.resolveAt_private hit
  cases pub
  exact ⟨q,hit,owner,priv,rfl⟩

/-- Even a newly imported worker of the same name cannot move the
    private entry already fixed by a record. -/
theorem assigned_disposer {p : Program} (mem : r ∈ p.records)
    (used : r.privateDisposer? = some (d.origin,d.name)) (priv : d.isPrivate) :
    (assignName shared (p.privateLinks archive) d i).name = d.name ++ "@" ++ d.origin := by
  have fixed : (p.privateLinks archive).fixed d := by
    have selected : (d.origin,d.name) ∈ p.records.filterMap (·.privateDisposer?) :=
      List.mem_filterMap.mpr ⟨r,mem,used⟩
    cases archive
    · unfold Program.privateLinks
      simp only [Bool.false_eq_true,↓reduceIte]
      split
      · simp_all
      · simpa [PrivateLinks.fixed,Std.HashSet.contains_ofList] using selected
    · rfl
  simp [assignName,fixed,priv]
  change ("" ++ d.name ++ "@" ++ d.origin ++ "") = d.name ++ "@" ++ d.origin
  simp

/-- Every private cleanup must be owned by its issuer. -/
theorem disposer_issuer (ready : Check.disposalWorker r d = .ok ()) (priv : d.isPrivate) :
    d.origin = (r.privateDisposer?.map Prod.fst).getD r.origin := by
  by_cases same : d.origin = (r.privateDisposer?.map Prod.fst).getD r.origin
  · exact same
  · simp [Check.disposalWorker,priv,same] at ready
    split at ready <;> contradiction

/-- Compiler stages leading to the source, final declaration and call
    scopes. The generated workers are read from the exact split lowering. -/
structure ScopeTrace (p : Program) (concrete : Bool) (deps : Imports) (memo : Option Memo) (bound : BoundBodies) where
  expanded : List Proc
  parallel : Program
  lowered : Program
  workers : List Proc
  residents : List (Proc × ResidentCall)
  localScope : ProcedureScope
  expand : p.procs.mapM (expandInput concrete) = .ok expanded
  providers : Check.parallelProviders {p with procs := expanded} (headers deps) = .ok parallel
  split : lowerSlices concrete parallel (headers deps) deps memo =
    .ok (lowered,workers,bound.authored,residents)
  bind : ProcedureScope.bind lowered.procs (lowered.privateLinks memo.isSome) = .ok localScope
  attach : localScope.addImports (headers deps) = .ok bound.scope
  source : bound.sourceScope = (bound.authored.map (·.scope)).getD bound.scope
  calls : bound.calls = callScope bound.scope (headers deps) workers bound.authored
  bodies : localScope.procs.mapM (bindBody bound.scope) = .ok bound.locals
  complete : bound.source.procs = bound.locals ++ headers deps

theorem ScopeTrace.published (t : ScopeTrace p mode deps memo b) (d : Proc) (mem : d ∈ t.localScope.procs) :
    ∃ dst ∈ b.source.procs, Preserved d dst := by
  obtain ⟨dst,m,run⟩ := mapM_keeps t.bodies mem
  rw [t.complete]
  exact ⟨dst,List.mem_append_left _ m,(publication run).decl⟩

theorem ScopeTrace.declarations (t : ScopeTrace p mode deps memo b) (dst : Proc) (mem : dst ∈ b.source.procs) :
    (∃ src ∈ t.localScope.procs, Publication src dst) ∨ dst ∈ headers deps := by
  rw [t.complete] at mem
  rcases List.mem_append.mp mem with mine | other
  · obtain ⟨src,m,run⟩ := mapM_produced t.bodies mine
    exact .inl ⟨src,m,publication run⟩
  exact .inr other

theorem scope_trace (h : bindBodies p concrete deps memo = .ok bound) :
    Nonempty (ScopeTrace p concrete deps memo bound) := by
  obtain ⟨expanded,first,h⟩ := bind_ok h
  obtain ⟨parallel,pres,h⟩ := bind_ok h
  obtain ⟨⟨lowered,workers,authored,residents⟩,sliced,h⟩ := bind_ok h
  obtain ⟨initial,bind_,h⟩ := bind_ok h
  obtain ⟨scope,attach,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨locals,loop,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  cases authored <;> try simp only [pure_bind] at h
  case' some => obtain ⟨_,_,h⟩ := bind_ok h
  all_goals
    cases Except.ok.inj h
    exact ⟨⟨expanded,parallel,lowered,workers,residents,initial,first,pres,sliced,bind_,attach,rfl,rfl,loop,rfl⟩⟩

theorem ScopeTrace.retained (t : ScopeTrace p mode deps memo b) (n) (inside : ConcreteName n t.localScope.procs) :
    ConcreteName n b.source.procs := by
  obtain ⟨d,m,name,params⟩ := inside
  obtain ⟨q,member,eq⟩ := t.published d m
  have key := congrArg Proc.name eq
  have size := congrArg Proc.params eq
  exact ⟨q,member,key.trans name,size.trans params⟩

theorem ScopeTrace.rechecked (t : ScopeTrace p true deps memo bound) :
    t.lowered = t.parallel ∧ bound.authored = none := by
  have e := Except.ok.inj t.split
  exact ⟨(congrArg Prod.fst e).symm, (congrArg (fun x => x.2.2.1) e).symm⟩

theorem ScopeTrace.owned (trace : ScopeTrace p mode {} none bound) (mem : d ∈ bound.source.procs) :
    ∃ src ∈ trace.localScope.procs, Publication src d :=
  (trace.declarations d mem).resolve_right (List.not_mem_nil)

private def Original (p : Program) (hs : List Proc) (es : List SliceInterface) (q : Program) (authored : Option ExclusiveSlices.Authored) : Prop :=
    match authored with
    | none => q = p
    | some a => ∃ base, ProcedureScope.bind p.procs = .ok base ∧
        base.addImports (hs ++ es.map SliceInterface.source) = .ok a.scope

private theorem original (done : ExclusiveSlices.lower p hs es name retain templates = .ok (q,ws,authored,rs)) :
    Original p hs es q authored := by
  cases ExclusiveSlices.emission done with
  | unchanged => rfl
  | expanded _ _ first attach => exact ⟨_,first,attach⟩

variable {p : Program} {deps : Imports} {bound : BoundBodies} {concrete : Bool} {memo : Option Memo}

def ScopeTrace.interfaceHeaders (_ : ScopeTrace p concrete deps memo bound) :=
  headers deps ++ if bound.authored.isSome then deps.slices.map SliceInterface.source else []

/-- The interface exposes lexical declarations before the split operation
    expands one child into a worker, its wrappers and their aliases. -/
theorem ScopeTrace.interface (trace : ScopeTrace p concrete deps memo bound) :
    ∃ base stable, ProcedureScope.bind trace.parallel.procs stable = .ok base ∧
      base.addImports trace.interfaceHeaders = .ok bound.sourceScope := by
  have h : Original trace.parallel (headers deps) deps.slices trace.lowered bound.authored := by
    cases concrete
    · exact original trace.split
    · simp only [trace.rechecked.2,Original]; exact trace.rechecked.1
  have owner := trace.source
  cases a : bound.authored
  · simp [Original,a] at h owner
    exact ⟨trace.localScope,trace.parallel.privateLinks memo.isSome,h ▸ trace.bind,by simpa [interfaceHeaders,a,owner] using trace.attach⟩
  · simp [Original,a] at h owner
    obtain ⟨base,init,imports⟩ := h
    exact ⟨base,.file,init,by simpa [interfaceHeaders,a,owner] using imports⟩

theorem ScopeTrace.call_visible (trace : ScopeTrace p concrete deps memo bound)
    (ordinary : name ∉ publishedNames trace.workers bound.authored) :
    bound.calls.resolve origin name kind = .ok q ↔
      Visible trace.lowered.procs (headers deps) trace.localScope.installed origin name q := by
  rw [trace.calls,callScope_resolve ordinary, resolve_iff trace.bind trace.attach]

theorem ScopeTrace.call_private (trace : ScopeTrace p concrete deps memo bound)
    (found : bound.calls.resolve origin name kind = .ok q) (private_ : q.isPrivate) :
    q.origin = origin ∨ name ∈ publishedNames trace.workers bound.authored := by
  by_cases generated : name ∈ publishedNames trace.workers bound.authored
  · exact .inr generated
  · rw [trace.calls,callScope_resolve generated] at found
    exact .inl (resolve_private trace.bind trace.attach found private_).1

/-- In the scope used for checking the caller's source declarations,
    resolving a private procedure requires its defining origin. -/
theorem bound_private (done : bindBodies p concrete deps memo = .ok bound)
    (found : bound.sourceScope.resolve origin name kind = .ok q) (private_ : q.isPrivate) :
    q.origin = origin := by
  obtain ⟨trace⟩ := scope_trace done
  obtain ⟨_,_,start,attach⟩ := trace.interface
  exact (resolve_private start attach found private_).1

theorem prepared_private (done : prepareBindings p concrete deps memo excluded = .ok unit)
    (found : unit.sourceScope.resolve origin name kind = .ok q) (private_ : q.isPrivate) :
    q.origin = origin := by
  obtain ⟨bound,ready,done⟩ := bind_ok done
  obtain ⟨⟨_,_⟩,_,done⟩ := bind_ok done
  cases Except.ok.inj done
  exact bound_private ready found private_

end Vive.Core.Admission

namespace Vive.Core.Check.Elaboration

/-- Generated calls can carry resolved type arguments. For a source call
    the lexical spelling comes from the parsed generic application. -/
def Spelling (line : Line) (call : Vive.Source.Invocation) (name : String) :=
  match line.resolvedCall with
  | some [] => name = call.target
  | some (_ :: _) => name = call.target.takeWhile (· != '<')
  | none => ∃ args : List String, Vive.Core.nameArg call.target = Except.ok (name,args)

theorem call_callee (prepared : prepareCall p scope methods d visible b line pc call results = .ok out) :
    ∃ name callee, Spelling line call name ∧ scope.resolveAt d.layoutSite line.issuedIn name = .ok callee := by
  unfold prepareCall at prepared
  obtain ⟨target,args,edge⟩ := call
  obtain ⟨⟨name,types⟩,spelled,rest⟩ := Result.bind_ok prepared
  obtain ⟨callee,found,_⟩ := Result.bind_ok rest
  refine ⟨name,callee,?_,Result.of_mapError found⟩
  cases h : line.resolvedCall with
  | none =>
    simp only [readTarget,h] at spelled
    obtain ⟨⟨_,spellings⟩,raw,spelled⟩ := Result.bind_ok spelled
    obtain ⟨_,_,spelled⟩ := Result.bind_ok spelled
    cases Except.ok.inj spelled
    simp only [Spelling,h]
    exact ⟨spellings,raw⟩
  | some ts =>
    cases ts <;> simp only [readTarget,h] at spelled <;> cases Except.ok.inj spelled <;> simp [Spelling,h]

end Vive.Core.Check.Elaboration

namespace Vive.Core
open Admission Check.Elaboration

theorem Admission.ScopeTrace.visible_callee (trace : ScopeTrace p concrete deps memo bound)
    (accepted : prepareCall bound.source bound.calls bound.methods caller frame b line pc call results = .ok out) :
    ∃ n q, Spelling line call n ∧ bound.calls.resolveAt caller.layoutSite line.issuedIn n = .ok q ∧
      (n ∈ publishedNames trace.workers bound.authored ∨
       match line.issuedIn with
       | none =>
         ProcedureScope.Visible trace.lowered.procs (headers deps) trace.localScope.installed caller.origin n q ∨
         (ProcedureScope.Visible trace.lowered.procs (headers deps) trace.localScope.installed q.origin n q ∧
          q.grants caller.layoutSite)
       | some file =>
         q.origin = file ∧ q.isPrivate ∧
         (ProcedureScope.Visible trace.lowered.procs (headers deps) trace.localScope.installed file n q ∨
          (q ∈ bound.calls.procs ∧ q.name = n ++ "@" ++ file))) := by
  obtain ⟨n,q,spec,chosen⟩ := call_callee accepted
  refine ⟨n,q,spec,chosen,?_⟩
  by_cases h : n ∈ publishedNames trace.workers bound.authored
  · exact Or.inl h
  right
  cases src : line.issuedIn <;> rw [src] at chosen
  · rcases ProcedureScope.resolveCall_source chosen with ordinary | ⟨fromOwner,permit⟩
    · exact .inl ((trace.call_visible h).mp ordinary)
    · exact .inr ⟨(trace.call_visible h).mp fromOwner,permit⟩
  · obtain ⟨owner,priv,hit⟩ := ProcedureScope.resolveAt_private chosen
    exact ⟨owner,priv,hit.imp_left (trace.call_visible h).mp⟩

theorem check_scope (done : check p = .ok graph) :
    ∃ bound unit, bindBodies p false {} none = .ok bound ∧ Nonempty (ScopeTrace p false {} none bound) ∧
      bound.check {} none {} = .ok unit ∧ unit.checked = graph := by
  obtain ⟨unit,prep,graphEq⟩ := check_prepared done
  obtain ⟨bound,ready,out⟩ := Result.bind_ok prep
  exact ⟨bound,unit,ready,scope_trace ready,out,graphEq⟩

end Vive.Core
