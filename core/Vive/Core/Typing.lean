-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Faults
import Vive.Core.Typing.Masks
import Vive.Core.Typing.Consequences

namespace Vive.Core.Typing

/-- Discover obligations only at reachable sites, propagating possible
    faults to named callers and alias restrictions to forwarded inputs. -/
def contracts (p : Checked) (plan : CallFrame.Plan) (frames : Frames) : Except Failure Notes := do
  let faulty ← Faults.collect p {plan,frames}
  Contracts.collect p {plan,frames,faulty}

/-- Every contract walk terminates, independently of whether the
    operand, protocol or structural permission checks will succeed. -/
theorem contracts_terminate (ok : Nominals.Admitted p.records) (plan : CallFrame.Plan) (frames : Frames) :
    ∃ n, contracts p plan frames = .ok n := by
  obtain ⟨faulty,direct⟩ := Faults.terminates p {plan,frames}
  obtain ⟨n,closed⟩ := Contracts.terminates ok {plan,frames,faulty}
  exact ⟨n,by rw [contracts,direct]; exact closed⟩

def certifyWith (p : Checked) (root : String) (plan : CallFrame.Plan) :=
  if Nominals.admits p.records then checked (inferWith p root plan (contracts p plan))
  else .error ⟨root,none,"growing recursive type argument"⟩

/-- All finite annotations except the preservation plan are existential.
    Frame contexts are justified by least extensions from the actual entries. -/
structure Implicit (p : Checked) (root : String) (plan : CallFrame.Plan) (n : Notes) : Prop where
  nominals : Nominals.Admitted p.records
  fixed : n.plan = plan
  contexts : Contexts p plan p.procs n.frames
  typed : WellTyped p root n

theorem Typable.implicit (h : Typable p root plan (contracts p plan) notes)
    (valid : Nominals.Admitted p.records) : Implicit p root plan notes := by
  obtain ⟨_,_,supplied⟩ := h.supplied
  exact ⟨valid,congrArg Notes.plan supplied,h.derived,h.typed⟩

theorem Implicit.typable (h : Implicit p root plan n) : ∃ m, Typable p root plan (contracts p plan) m := by
  obtain ⟨_,rfl,derived,typed⟩ := h
  obtain ⟨faulty,direct,covered⟩ := Faults.complete typed
  obtain ⟨permissions,shared,closed,valid⟩ := Contracts.complete covered
  let out := {n with faulty,permissions,shared}
  refine ⟨out,derived,⟨{out with grants := {}},?_,rfl⟩,valid⟩
  change contracts p n.plan n.frames = _
  rw [contracts,direct]
  exact closed

theorem certifyWith_sound (ok : certifyWith p root plan = .ok proof) : Implicit p root plan proof.val := by
  unfold certifyWith at ok
  split at ok
  · rename_i decls
    exact (checked_sound _ ok).implicit (Nominals.admits_iff.mp decls)
  · contradiction

theorem certifyWith_iff : (certifyWith p root plan).isOk ↔ ∃ n, Implicit p root plan n := by
  constructor
  · intro ok
    cases result : certifyWith p root plan with
    | error why => rw [result] at ok; contradiction
    | ok proof => exact ⟨proof.val,certifyWith_sound result⟩
  · rintro ⟨n,h⟩
    rw [certifyWith,if_pos (Nominals.admits_iff.mpr h.nominals),checked_iff]
    exact h.typable

instance : Decidable (∃ n, Implicit p root plan n) := decidable_of_iff _ certifyWith_iff

/-- The inferred annotations and their typing proof, or the first failed obligation. -/
abbrev CheckResult (p : Checked) (root : String) :=
  Certification.Result { notes // WellTyped p root notes }

def certify (p : Checked) (root : String) : CheckResult p root :=
  certifyWith p root (CallFrame.infer p)

abbrev TypedEntry (p : Checked) (name : String) := Result { notes // WellTyped p name notes }

abbrev Entries (p : Checked) := (name : String) → TypedEntry p name

def typedEntry (p : Checked) (name : String) : TypedEntry p name :=
  (certify p name).mapError (·.reason)

/-- One lazy check of all procedures. Only the entry proof changes per name. -/
structure Family (p : Checked) where
  root : String
  evidence : Thunk (TypedEntry p root)

def Family.prepare (p : Checked) (root : String) : Family p :=
  ⟨root, Thunk.mk fun _ => typedEntry p root⟩

def Family.select (initial : Family p) (name : String) : TypedEntry p name := do
  let evidence ← initial.evidence.get
  let some ⟨q,hit⟩ := (p.findProc? name).attach | throw s!"missing worker '{name}'"
  if h : body q then
    return ⟨evidence.val,{ evidence.property with entry := ⟨q,hit,h⟩ }⟩
  else throw s!"'{name}' has no ordinary worker"

theorem certify_iff : (certify p root).isOk ↔ ∃ n, Implicit p root (CallFrame.infer p) n :=
  certifyWith_iff

theorem Implicit.principal (h : Implicit p root plan notes) (member : q ∈ p.procs) (impl : body q) :
    let g := env p q.decl plan
    ∃ t, notes.frames[q.decl.name]? = some t ∧ Flow.Inferred g q.code t ∧ Flow.Principal g q.code t := by
  obtain ⟨t,atPC,path⟩ := h.contexts.procedure h.typed.procedures member impl
  have fits := Flow.explicit h.typed member impl
  have table : notes.point q.decl.name = Flow.lookup t := by
    funext pc
    simp [Notes.point,atPC,Flow.lookup]
  rw [table,h.fixed] at fits
  exact ⟨t,atPC,path,Flow.principal path fits.scope⟩

private theorem Implicit.subsites (h : Implicit p root plan n) (typed : WellTyped p root m)
    (same : m.plan = plan) : Contracts.ActiveWithin p n m := by
  intro q mem pc hi on
  by_cases impl : body q
  · obtain ⟨t,atPC,_,_,least⟩ := h.principal mem impl
    have model := Flow.explicit typed mem impl
    rw [same] at model
    obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp on
    have mark : Flow.lookup t pc = some s := by simpa [Notes.point,atPC,Flow.lookup] using hs
    obtain ⟨v,hit,_⟩ := least _ model pc hi s mark
    exact Option.isSome_iff_exists.mpr ⟨v,hit⟩
  have empty := (typed.atProc q mem).2
  rw [if_neg impl] at empty
  simp [Array.isEmpty] at empty
  simp [empty] at hi

/-- Every valid typing at this plan includes the effects, structural
    permissions and shared-input restrictions in the returned certificate. -/
theorem certified_minimal (ok : certifyWith p root plan = .ok proof)
    (typed : WellTyped p root m) (same : m.plan = plan) :
    (∀ x ∈ proof.val.faulty, x ∈ m.faulty) ∧
    (∀ x ∈ proof.val.permissions, x ∈ m.permissions) ∧
    (∀ x ∈ proof.val.shared, x ∈ m.shared) := by
  have h := certifyWith_sound ok
  have on := h.subsites typed same
  simp only [certifyWith,Nominals.admits_iff.mpr h.nominals,if_true] at ok
  obtain ⟨data,run,eq⟩ := (checked_sound _ ok).supplied
  let n : Notes := {plan,frames := proof.val.frames}
  unfold contracts at run
  cases done : Faults.collect p n with
  | error => rw [done] at run; contradiction
  | ok faults =>
    rw [done] at run
    obtain ⟨little,needs⟩ := Faults.minimal (n := n) typed on same.symm done
    obtain ⟨kept,uses,shared⟩ := Contracts.least (n := {n with faulty := faults}) typed on same.symm needs run
    rw [eq]
    exact ⟨kept ▸ little,uses,shared⟩

/-- Any explicit solution must agree on the exact grants assigned by the
    reader, including repeated entries to a worker or a loop. -/
theorem certified_grants (ok : certifyWith p root plan = .ok proof) (typed : WellTyped p root m)
    (same : m.plan = plan) (mem : q ∈ p.procs) (pc : Nat) (grant : Standard.Ctx)
    (hit : (proof.val.grants.getD q.decl.name {})[pc]? = some grant) :
    (m.grants.getD q.decl.name {})[pc]? = some grant := by
  have sub := (certified_minimal ok typed same).1
  have growth := (certifyWith_sound ok).nominals
  simp only [certifyWith,Nominals.admits_iff.mpr growth,if_true] at ok
  rw [checked_grants ok] at hit
  exact Authority.minimal typed.procedures mem
    (fun h => Faults.narrower_grants sub (typed.grants h q mem)) pc grant hit

/-- The actual reader's table, including both ordinary exits of every
    recursive call, is a fixed point with a finite derivation. -/
theorem certified_procedure (ok : certify p root = .ok proof) (member : q ∈ p.procs) (impl : body q) :
    let g := env p q.decl proof.val.plan
    ∃ t, proof.val.frames[q.decl.name]? = some t ∧ Flow.Inferred g q.code t ∧
      Flow.Principal g q.code t := by
  have h := certifyWith_sound ok
  rw [h.fixed]
  exact h.principal member impl

/-- Once a body is entered, its inferred table contains exactly the
    sites reached under the checked successor rules. A disconnected
    cycle cannot justify phantom effects by referring to itself. -/
theorem certified_sites (ok : certify p root = .ok proof) (entered : Reached p root proof.val q 0) :
    proof.val.active q.decl.name pc ↔ Reached p root proof.val q pc := by
  obtain ⟨mem,impl,_⟩ := reachable_typed proof.property entered
  constructor
  · intro active
    obtain ⟨t,hit,path,sol,least⟩ := certified_procedure ok mem impl
    have atSite : proof.val.point q.decl.name = Flow.lookup t := by
      funext i
      simp [Notes.point,hit,Flow.lookup]
    have shape := ((Analysis.Domain.arrays_iff _).mp path.closed.1).1
    have size : t.size = q.code.size := by simpa [Analysis.Propagation.start] using shape.symm
    obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp active
    rw [atSite] at hs
    have bound : pc < q.code.size := by
      apply Decidable.byContradiction; intro bad
      simp [Flow.lookup,getElem?_neg t pc (by omega)] at hs
    classical
    let keep := fun i => if Reached p root proof.val q i then Flow.lookup t i else none
    have valid : Flow.Solution (env p q.decl proof.val.plan) q.code keep := by
      refine ⟨?_,?_,?_⟩
      · intro k hk x hx
        unfold keep at hx
        split at hx
        · exact sol.scope k hk x hx
        · contradiction
      · intro nonempty
        simpa [Flow.Accepts,keep,entered] using sol.entry nonempty
      intro i x ins mark fetch k out edge
      unfold keep at mark
      split at mark
      · rename_i here
        have toK : Reached p root proof.val q k := here.next fetch (by simpa [atSite,mark] using edge)
        simpa [Flow.Accepts,keep,toK] using sol.next i x ins mark fetch k out edge
      · contradiction
    obtain ⟨_,live,_⟩ := least _ valid pc bound s hs
    unfold keep at live
    split at live <;> first | assumption | contradiction
  · intro visit
    obtain ⟨_,_,_,s,present,_⟩ := reachable_typed proof.property visit
    exact Option.isSome_iff_exists.mpr ⟨s,present⟩

/-- Existence of valid admission masks for the resolved instructions.
    The graph supplies declarations and code. Its mask fields are ignored. -/
def Resolved (p : Checked) (root : String) (plan : CallFrame.Plan) : Prop :=
  ∃ labels n, Implicit (Masks.mark p labels) root plan n

theorem resolved_erase : Resolved (Masks.mark p labels) root plan ↔ Resolved p root plan := by
  simp only [Resolved,Masks.overwrites]

theorem Implicit.rebuild (typed : Implicit p root plan n) :
    Implicit (Masks.mark p (Masks.infer n.frames)) root plan n :=
  ⟨typed.nominals,typed.fixed,Masks.contexts.mpr typed.contexts,Masks.restores typed.typed⟩

/-- The returned graph changes only the two mask fields. Its derivation
    is checked against the slots, graph and named callees that are used. -/
structure Reconstruction (p : Checked) (root : String) (plan : CallFrame.Plan) where
  graph : Checked
  notes : Notes
  emitted : graph = Masks.mark p (Masks.infer notes.frames)
  checked : Implicit graph root plan notes

private theorem required_masks (sol : Resolved p root plan) (path : Contexts p plan p.procs t) :
    ∃ n, Implicit (Masks.mark p (Masks.infer t)) root plan n := by
  obtain ⟨_,n,h⟩ := sol
  have same := (Masks.contexts.mp h.contexts).unique path
  exact ⟨n,by simpa only [Masks.overwrites,same] using h.rebuild⟩

/-- Infer arrival contexts once, materialize their masks, then check all
    local, call and protocol requirements on the resulting graph. -/
private def resolve (p : Checked) (root : String) (plan : CallFrame.Plan) :
    Decision (fun x : Checked × Notes => x.1 = Masks.mark p (Masks.infer x.2.frames) ∧
      Implicit x.1 root plan x.2) (¬Resolved p root plan) :=
  if good : Nominals.Admitted p.records then
    match contexts p plan p.procs with
    | .failed why no => .failed why fun ⟨_,n,h⟩ => no n.frames (Masks.contexts.mp h.contexts)
    | .found frames path =>
      let graph := Masks.mark p (Masks.infer frames)
      have derived : Contexts graph plan graph.procs frames := Masks.contexts.mpr path
      match usingContexts graph root plan (contracts graph plan) (.found frames derived) with
      | .found notes cert =>
        .found (graph,notes) ⟨by rw [cert.derived.unique derived],cert.implicit good⟩
      | .failed why no => .failed why fun sol => by
        obtain ⟨_,h⟩ := required_masks sol path
        obtain ⟨n,valid⟩ := h.typable
        exact no n valid
  else .failed ⟨root,none,"growing recursive type argument"⟩ fun ⟨_,_,h⟩ => good h.nominals

def reconstruct (p : Checked) (root : String) (plan : CallFrame.Plan) :
    Except Failure (Reconstruction p root plan) :=
  match resolve p root plan with
  | .found x h => .ok ⟨x.1,x.2,h.1,h.2⟩
  | .failed why _ => .error why

theorem reconstruct_iff : (reconstruct p root plan).isOk ↔ Resolved p root plan := by
  unfold reconstruct
  cases resolve p root plan with
  | found x h => exact ⟨fun _ => ⟨_,x.2,h.1 ▸ h.2⟩,fun _ => rfl⟩
  | failed _ no => exact ⟨by intro h; contradiction,fun h => (no h).elim⟩

instance : Decidable (Resolved p root plan) := decidable_of_iff _ reconstruct_iff

/-- On a reconstructed graph, validating the production input amounts
    exactly to comparing its recorded live bits and unwind obligations. -/
theorem Reconstruction.agrees_iff (a : Reconstruction p root plan) :
    (certifyWith p root plan).isOk ↔ Masks.Agrees p a.notes.frames := by
  have typed := a.checked
  rw [a.emitted] at typed
  have path := Masks.contexts.mp typed.contexts
  rw [certifyWith_iff]
  constructor
  · rintro ⟨n,t⟩
    rw [← t.contexts.unique path]
    exact (Masks.original_iff t.rebuild.typed).mp t.typed
  · intro matchAll
    exact ⟨a.notes,typed.nominals,typed.fixed,path,(Masks.original_iff typed.typed).mpr matchAll⟩

/-- The ordinary proof query validates the original masks. It never
    substitutes the reconstructed masks to get a successful answer. -/
theorem certified_masks (ok : certify p root = .ok proof) :
    (reconstruct p root (CallFrame.infer p)).isOk ∧ Masks.Agrees p proof.val.frames := by
  have h := certifyWith_sound ok
  exact ⟨reconstruct_iff.mpr ⟨_,_,h.rebuild⟩,(Masks.original_iff h.rebuild.typed).mp proof.property⟩

end Vive.Core.Typing
