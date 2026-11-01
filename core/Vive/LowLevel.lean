import Vive.StandardHistory

namespace Vive.LowLevel

open Language
open Standard (Ctx Op Cut Local Shared Event)

abbrev Instruction := Language.Instr Op Cut
abbrev Procedure := Elaborate.SourceProc Ctx Op Cut
abbrev Source := Elaborate.Source Ctx Op Cut
abbrev Checked := StandardFrontend.Checked

def compile := StandardFrontend.compile
def compileDocument := StandardFrontend.compileDocument

/-- Certify a resolved scheduler graph with the model's block invariants. -/
def certify (symbols : Array FrameCalls.Proc) (cold : Array Bool) (source : Source) : Frontend.Result Checked := do
  match accepted : Elaborate.infer Standard.rules source with
  | .ok core => return (Frontend.Compiled.ofModel symbols cold (source.map Elaborate.SourceProc.blocks)
      core (Elaborate.infer_checked _ _ accepted) (Elaborate.infer_erases _ _ accepted))
  | .error err =>
    let name := (symbols[err.proc]?.map (·.name)).getD s!"procedure {err.proc}"
    let block := err.block.elim "" fun pc => s!" block {pc}"
    throw s!"{name}{block}: {err.reason}"

/-- Submit a resolved procedure table with raw slots and optional cold hints. -/
def compileSource (procs : List (String × Procedure))
    (isCold : String → Bool := fun _ => false) : Frontend.Result Checked := do
  if procs.isEmpty then throw "no procedures"
  let names := procs.map Prod.fst
  unless names.Nodup do throw "duplicate procedure name"
  let symbols := names.toArray.map fun name => ({name, origin := "", slots := []} : FrameCalls.Proc)
  certify symbols (names.map isCold).toArray (procs.map Prod.snd)

/-- Resources supplied by the host of a closed program. Each named FIFO end
starts open on the same empty FIFO. An omitted end starts closed. -/
structure Grants where
  slots : Nat
  ends : Channel.Rights
  publication : Bool
  transaction : Bool

private def granted (enabled : Bool) (value : α) : Option α :=
  if enabled then some value else none

def Grants.ofEntry (t : Ctx) : Grants :=
  ⟨t.1.1.length, t.1.2, t.2.1.isSome, t.2.2.isSome⟩

def Grants.entry (a : Grants) : Ctx :=
  ((List.replicate a.slots .vacant, a.ends),
    granted a.publication .root, granted a.transaction (.live .fresh))

def Grants.terminal (a : Grants) (t : Ctx) : Prop :=
  System.Kind.owner ∉ t.1.1 ∧ t.1.2 = {} ∧
  t.2.1 = granted a.publication .observed ∧ t.2.2 = granted a.transaction .settled

private instance (a : Grants) (t : Ctx) : Decidable (a.terminal t) := by
  unfold Grants.terminal; infer_instance

def Grants.initial (a : Grants) (id : Nat) : Local :=
  ((System.initial a.slots, {owned := a.ends}),
    granted a.publication {}, granted a.transaction (some id))

def Grants.shared (a : Grants) : Shared 3 :=
  (((), {ends := a.ends}), Publish.Raw.empty 3, {})

def Grants.territory (a : Grants) : Standard.Territory :=
  ((List.range a.slots, .both), granted a.publication (), granted a.transaction true)

structure Executable (p : Checked) where
  mainId : Nat
  decl : Proc Ctx Op Cut
  lookup : p.core[mainId]? = some decl
  hostEntry : p.checkHostEntry mainId 0 = .ok ()
  grants : Grants
  fresh : decl.entry = grants.entry
  terminal : ∀ b, grants.terminal (pick decl.exits b)

def Executable.initial {p : Checked} (e : Executable p) (id : Nat) :=
  e.grants.initial id

def Executable.shared {p : Checked} (e : Executable p) := e.grants.shared

def checkExecutable (p : Checked) : Frontend.Result (Executable p) := do
  let i ← Frontend.nameIndex "entry procedure" "main" p.names
  match host : p.checkHostEntry i 0, found : p.core[i]? with
  | .error message, _ => throw message
  | .ok (), none => throw "missing entry procedure"
  | .ok (), some decl =>
    let grants := Grants.ofEntry decl.entry
    if start : decl.entry = grants.entry then
      if ends : grants.terminal decl.exits.1 ∧ grants.terminal decl.exits.2 then
        return ⟨i, decl, found, host, grants, start, fun b => by cases b <;> first | exact ends.2 | exact ends.1⟩
      else throw "both main exits must release owners, close FIFO ends, observe a granted publication and settle a granted transaction"
    else throw "main must start with vacant slots and only fresh grants (@tx, @rx, @pub:root, @txn:fresh)"

private theorem Grants.initialized (a : Grants) (id : Nat) :
    (Standard.model 1 Standard.ticket id).rep a.territory a.entry (a.initial id) a.shared := by
  refine ⟨⟨System.initial_rep _, ⟨rfl, ?_, fun _ _ => rfl, ?_⟩⟩, ?_, ?_⟩
  · intro side _; cases side <;> rfl
  · intro _ h; cases h
  · cases present : a.publication <;> simp only [Grants.territory, Grants.entry,
      Grants.initial, granted, present, Bool.false_eq_true, ↓reduceIte] <;>
      first | exact Frame.Rep.empty | exact Frame.Rep.held True.intro
  · cases present : a.transaction <;> simp only [Grants.territory, Grants.entry,
      Grants.initial, granted, present, Bool.false_eq_true, ↓reduceIte] <;>
      first | exact Frame.Rep.empty | exact Frame.Rep.held ⟨rfl, rfl, rfl, rfl⟩

private theorem Grants.world (a : Grants) (id : Nat) :
    (Standard.model 1 Standard.ticket id).world a.shared := by
  exact ⟨⟨True.intro, by constructor <;> simp [Grants.shared]⟩,
    Publish.empty_valid _, ⟨by change 0 ≤ 1; decide, Or.inl rfl⟩⟩

/-- A program that received no publication or transaction cannot change the
corresponding store, even while other children are running or waiting. -/
structure Untouched (a : Grants) (before after : Shared 3) : Prop where
  publication : a.publication = false → before.2.1 = after.2.1
  transaction : a.transaction = false → before.2.2 = after.2.2

private theorem untouched_step {a : Grants} {id : Nat}
    (step : (Standard.model 1 Standard.ticket id).acts a.territory g h) : Untouched a g h := by
  constructor
  · intro absent
    have act := step.2.1
    change (Frame.model (AtomicLibrary.model Standard.ticket)).acts
      (granted a.publication ()) g.2.1 h.2.1 at act
    rw [absent] at act
    exact act
  · intro absent
    have act := step.2.2
    change (Frame.model (ProtocolLibrary.model id)).acts
      (granted a.transaction true) g.2.2 h.2.2 at act
    rw [absent] at act
    exact act

private theorem untouched_run {p : Checked} {a : Grants} {id : Nat}
    (typed : Typed Standard.rules (Standard.model 1 Standard.ticket id) p.core a.territory g outs s)
    (world : (Standard.model 1 Standard.ticket id).world g)
    (ran : run (Standard.runtime 1 Standard.ticket) (erase p.core) s g turns = some (t,h)) :
    Untouched a g h := by
  induction turns generalizing s g with
  | nil => cases ran; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons turn tail ih =>
    obtain ⟨⟨u,v⟩, one, rest⟩ := Option.bind_eq_some.mp ran
    have first := untouched_step (Language.step_acts (Standard.laws 1 Standard.ticket id)
      p.admitted typed world one)
    obtain ⟨u',v', single, next, valid⟩ := Language.prefixes (Standard.laws 1 Standard.ticket id)
      p.admitted typed world [turn]
    change run _ (erase p.core) _ _ [turn] = some (u',v') at single
    simp only [run,one,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at single
    obtain ⟨rfl,rfl⟩ := single
    have last := ih next valid rest
    exact ⟨fun m => (first.publication m).trans (last.publication m),
      fun m => (first.transaction m).trans (last.transaction m)⟩

theorem absent_unchanged {p : Checked} (e : Executable p) (id : Nat)
    (ran : run (Standard.runtime 1 Standard.ticket) p.image
      (.active e.mainId 0 (e.initial id)) e.shared turns = some (s,g)) : Untouched e.grants e.shared g := by
  obtain ⟨_,_,start,typed,world,_⟩ := checked_run (Standard.laws 1 Standard.ticket id)
    p.admitted e.lookup (e.fresh ▸ e.grants.initialized id) (e.grants.world id) []
  cases start
  rw [← p.sameInstructions] at ran
  exact untouched_run typed world ran

/-- The runtime observations on either return depend on what this entry received. -/
structure Returned (a : Grants) (id : Nat) (issued : List System.Identity) (x : Local)
    (g : Shared 3) : Prop where
  receipts : (x.1.1.flatMap System.Row.terminalIds).Perm issued
  once : (x.1.1.flatMap System.Row.terminalIds).Nodup
  closed : g.1.2.ends = {}
  drained : g.1.2.pending = []
  publication : if a.publication then ∃ cell, x.2.1 = some cell ∧
      AtomicLibrary.Granted Standard.ticket cell g.2.1 ∧
      g.2.1.plainRead cell.cursor Standard.ticket.slot = .ok cell.value
    else x.2.1 = none
  transaction : if a.transaction then ProtocolLibrary.Settled id g.2.2 else x.2.2 = none

private theorem returned {a : Grants} {id : Nat} {t : Ctx}
    (rep : (Standard.model 1 Standard.ticket id).rep a.territory t x g)
    (world : (Standard.model 1 Standard.ticket id).world g) (exitTy : a.terminal t)
    (births : (System.born x.1.1).Perm issued) : Returned a id issued x g := by
  obtain ⟨released, noEnds, observed, settled⟩ := exitTy
  obtain ⟨receipts, once⟩ := System.receipts_on_return rep.1.1 released
  have tx := rep.1.2.link .tx rfl
  have rx := rep.1.2.link .rx rfl
  rw [noEnds] at tx rx
  have closed : g.1.2.ends = {} := by
    cases eq : g.1.2.ends with
    | mk u v => simp [eq, Channel.Rights.has] at tx rx; simp [tx, rx]
  refine ⟨receipts.trans births, once, closed, world.1.2.drained (by rw [closed]), ?_, ?_⟩
  · have fit := rep.2.1
    change Frame.Rep (AtomicLibrary.model Standard.ticket) _ (granted a.publication ())
      t.2.1 x.2.1 at fit
    rw [observed] at fit
    cases present : a.publication <;> rw [present] at fit <;> simp only [granted,
      Bool.false_eq_true, ↓reduceIte] at fit ⊢
    · generalize hx : x.2.1 = v at fit ⊢
      cases fit; rfl
    · generalize hx : x.2.1 = v at fit ⊢
      cases fit with | held valid => exact ⟨_, rfl, valid⟩
  · have fit := rep.2.2
    change Frame.Rep (ProtocolLibrary.model id) _ (granted a.transaction true)
      t.2.2 x.2.2 at fit
    rw [settled] at fit
    cases present : a.transaction <;> rw [present] at fit <;> simp only [granted,
      Bool.false_eq_true, ↓reduceIte] at fit ⊢
    · generalize hx : x.2.2 = v at fit ⊢
      cases fit; rfl
    · generalize hx : x.2.2 = v at fit
      cases fit with | held valid => exact valid.2.2

/-- The actual image resolved by the frontend is safe on every finite schedule.
Synchronous heap unwind at any prefix releases each observed allocation once,
including allocations held by suspended callers and forked children. External
transactions settle according to their protocol on a program return. -/
theorem executable_safe {p : Checked} (e : Executable p) (id : Nat)
    (turns : List (Turn Event)) :
    let start : Machine Local Cut := .active e.mainId 0 (e.initial id)
    let issued := StandardHistory.history 1 Standard.ticket p.image start e.shared turns
    let model := Standard.model 1 Standard.ticket id
    ∃ s g, run (Standard.runtime 1 Standard.ticket) p.image start e.shared turns = some (s,g) ∧
      model.world g ∧ StandardHistory.HeapPrefix s issued ∧ StandardHistory.HeapUnwind s issued ∧
      ∀ b x, s.result? = some (b,x) →
        model.rep e.grants.territory (pick e.decl.exits b) x g ∧ Returned e.grants id issued x g := by
  obtain ⟨s,g,ran,typed,good,fin⟩ := checked_run (Standard.laws 1 Standard.ticket id)
    p.admitted e.lookup (e.fresh ▸ e.grants.initialized id) (e.grants.world id) turns
  rw [p.sameInstructions] at ran
  have custody := StandardHistory.typed_custody typed
  have unique := custody.names.nodup_iff.mpr custody.unique
  have actual := StandardHistory.run_births ran
  simp only [StandardHistory.rows, StandardHistory.heapTree, System.allRows, Grants.initial,
    System.initial_born, List.nil_append] at actual
  have hp : StandardHistory.HeapPrefix s _ := ⟨(System.global_accounted custody.good).trans actual,
    System.global_nodup custody.good unique, System.forkSafe_of_banks _ unique⟩
  refine ⟨s, g, ran, good, hp, hp.unwind, ?_⟩
  intro b x out
  have rep := fin b x out
  exact ⟨rep, returned rep good (e.terminal b) (StandardHistory.result_rows out ▸ actual)⟩

end Vive.LowLevel
