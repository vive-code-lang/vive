-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Except
import ViveProofs.Execution
import ViveProofs.HostEntry.InputTypes
import ViveProofs.HostEntry.Outputs
import ViveProofs.HostEntry.Stores
import ViveProofs.HostEntry.Source

/-!
# The public reference runner (VC-003, VC-004, VC-013, VC-018)

A public observation is a specialized entry, a bound argument frame, a
completed call and its report. The call uses the graph selected by
`lowerKeys` after assembly leaves take their reference fallback.
-/

namespace ViveProofs.HostEntry

open Vive.Core Reference Vive.Compiler
open Machine (Stop)
open Execution (Exit NonOwning Covers)

/-- Before any arguments are read, the runner specializes the entry and
requires a public scalar result interface and a closed callable graph. -/
structure Prepared (p : Checked) (name : String) (graph : Checked) (proc : CheckedProc) : Prop where
  specialized : ∃ g, lowerKeys p name = .ok g ∧ g.declineAssembly = graph
  closed : graph.procs.find? (·.decl.nativeLeaf.isSome) = none
  resolved : graph.findProc? name = some proc
  capabilities : Capabilities.checkCallableRoot graph proc.decl.name = .ok ()
  signature : proc.decl.hostEntryResults (byteSlices := true) = .ok (vacantParams proc.decl.args.zipIdx)

private theorem checkedSignature {d : Proc} (checked : d.hostEntryResults (byteSlices := true) = .ok outputs) :
    d.hostEntryResults (byteSlices := true) = .ok (vacantParams d.args.zipIdx) ∧ NonOwning records d ∧ d.params = [] := by
  have result := checked
  unfold Proc.hostEntryResults at checked
  obtain ⟨_, _, checked⟩ := Result.bind_ok checked
  split at checked
  · rename_i valid
    simp only [Bool.false_and, Bool.or_false, Bool.and_eq_true, List.all_eq_true] at valid
    split at checked
    · cases checked
    cases checked
    refine ⟨result, List.all_eq_true.mpr ?_, by simpa using valid.1⟩
    intro s hit
    have ok := valid.2 s hit
    simp only [Ty.isMemoryView, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
    cases kind : s.ty <;> simp [kind, Ty.isScalar, Ty.isByteView, Ty.isHostBorrow] at ok
    all_goals try rfl
    case integer d =>
      simp only [FrameOccupancy.Composition.layout, FrameOccupancy.Composition.Layout.integer]
      split <;> rfl
    case host tag => cases tag <;> rfl
  · split at checked <;> cases checked

theorem Prepared.nonOwning (prep : Prepared p name graph proc) : NonOwning graph.records proc.decl :=
  (checkedSignature prep.signature).2.1

theorem Prepared.concrete (prep : Prepared p name graph proc) : proc.decl.params = [] :=
  (checkedSignature (records := graph.records) prep.signature).2.2

theorem Prepared.checked (make : prepareHostEntry p name = .ok entry) :
    Prepared p name entry.program entry.proc := by
  unfold prepareHostEntry at make
  obtain ⟨g, lower, make⟩ := Result.bind_ok make
  simp only [pure_bind] at make
  split at make
  · cases make
  · rename_i closed
    obtain ⟨proc, found, make⟩ := Result.bind_ok make
    obtain ⟨_, caps, make⟩ := Result.bind_ok make
    obtain ⟨_, result, out⟩ := Result.bind_ok make
    cases out
    exact ⟨⟨g, lower, rfl⟩, Option.eq_none_iff_forall_not_mem.mpr closed,
      by simpa using Provider.resolved found, caps, (checkedSignature (records := g.records) result).1⟩

theorem prepared (make : prepareHostEntry p name = .ok entry) :
    ∃ graph proc, Prepared p name graph proc := ⟨_, _, Prepared.checked make⟩

theorem Prepared.made (prep : Prepared p name graph proc) :
    ∃ e, prepareHostEntry p name = .ok e ∧ e.program = graph ∧ e.proc = proc := by
  obtain ⟨⟨g, lower, rfl⟩, closed, hit, caps, results⟩ := prep
  simp only [prepareHostEntry, lower, closed, Machine.findProc, hit, caps, results,
    bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl, rfl, rfl⟩

/-- The run starts from the declared inputs and returns the report of the selected call. -/
def Invocation (graph : Checked) (proc : CheckedProc) (inputs : List HostInput)
    (fuel : Nat) (policy : RunPolicy) (report : RunReport) (regions : Array ByteArray) : Prop :=
  ∃ args initial stop final, Initial graph proc.decl inputs args initial ∧
    Scheduler.callable graph proc args policy fuel initial = .ok (stop, final) ∧
    Reported graph proc.decl stop final report regions

private structure Behavior (graph : Checked) (proc : CheckedProc) (inputs : List HostInput)
    (fuel : Nat) (policy : RunPolicy) (run : Result (RunReport × Array ByteArray)) : Prop where
  report : ∀ r bytes, run = .ok (r, bytes) ↔ Invocation graph proc inputs fuel policy r bytes
  failed : ∀ args initial msg, Initial graph proc.decl inputs args initial →
    Scheduler.callable graph proc args policy fuel initial = .error msg → run = .error msg

private theorem bindLoop {graph : Checked} {proc : CheckedProc} {build : Result Arguments.State}
    (built : ∀ st, build = .ok st ↔ ∃ args added,
      Arguments graph.records proc.decl.args inputs graph.byteData.size args added ∧
      st = ⟨args.toArray, graph.byteData.map ByteArray.mk ++ added, []⟩) :
    (do let st ← build; return (st.fst, {regions := st.snd.fst : Memory})) = .ok (args,initial) ↔
      Initial graph proc.decl inputs args initial := by
  rw [except_bind_ok_iff]
  constructor
  · rintro ⟨st, bound, out⟩
    obtain ⟨_, added, inputs, rfl⟩ := (built st).mp bound
    cases out
    exact ⟨added, by simpa using inputs, rfl⟩
  · rintro ⟨added, inputs, rfl⟩
    exact ⟨_, (built _).mpr ⟨args.toList, added, inputs, rfl⟩, by simp [pure, Except.pure]⟩

private theorem dropLiterals (graph : Checked) (m : Memory) :
    (if graph.byteData.isEmpty then m.regions else m.regions.extract graph.byteData.size m.regions.size) =
      m.regions.drop graph.byteData.size := by
  split <;> simp_all


private theorem mapError_ok {r : Except α β} : r.mapError f = .ok v ↔ r = .ok v := by
  cases r <;> simp [Except.mapError]

/-- The argument frame and store produced by the public binding loop. -/
theorem bound (make : prepareHostEntry p name objects select = .ok entry) :
    entry.bind inputs = .ok (args,m) ↔ Initial entry.program entry.proc.decl inputs args m := by
  unfold prepareHostEntry at make
  obtain ⟨g, _, make⟩ := Result.bind_ok make
  simp only [pure_bind] at make
  split at make
  · cases make
  obtain ⟨proc, _, make⟩ := Result.bind_ok make
  obtain ⟨_, _, make⟩ := Result.bind_ok make
  obtain ⟨_, _, out⟩ := Result.bind_ok make
  cases out
  simp only [Vive.Core.HostEntry.bind, Vive.Core.HostEntry.bindWith]
  by_cases count : (proc.decl.args.filter Slot.live).length = inputs.length
  · simp only [count, beq_self_eq_true, ↓reduceIte, pure_bind]
    apply bindLoop
    intro st
    rw [Arguments.loop_iff (rs := g.declineAssembly.records) count.symm]
    · simp
    · intro s args mem xs notLive
      simp [notLive, pure, Except.pure, bind, Except.bind]
    · intro s args mem x xs out live
      simp only [live, ↓reduceIte]
      simp only [except_bind_ok_iff, Prod.exists, mapError_ok, bind_iff, pure, Except.pure, Except.ok.injEq]
      constructor
      · rintro ⟨v, _, ⟨added, b, rfl⟩, rfl⟩
        exact ⟨v, added, b, rfl⟩
      · rintro ⟨v, added, b, rfl⟩
        exact ⟨v, _, ⟨added, b, rfl⟩, rfl⟩
  · simp only [beq_iff_eq, count, ↓reduceIte, throw, MonadExceptOf.throw, bind, Except.bind, reduceCtorEq, false_iff]
    rintro ⟨_, given, _⟩
    exact count given.arity.symm

/-- Invalid public inputs are refused before execution, regardless of the result type. -/
theorem rejects (make : prepareHostEntry p name objects select = .ok entry)
    (bad : ¬ ValidInputs entry.program.records entry.proc.decl.args xs) :
    ∃ e, entry.bind xs = .error e ∧ entry.runObserved xs fuel policy = .error e := by
  cases got : entry.bind xs with
  | error e => exact ⟨e, rfl, by simp [Vive.Core.HostEntry.runObserved, got, bind, Except.bind]⟩
  | ok pair =>
    obtain ⟨_, args, _⟩ := (bound make).mp got
    exact (bad args.valid).elim

/-- Public decoding agrees with the receipt and region specification. -/
theorem reported (make : prepareHostEntry p name = .ok entry) :
    entry.report stop final = .ok (report,regions) ↔ Reported entry.program entry.proc.decl stop final report regions := by
  have prep := Prepared.checked make
  generalize graph : entry.program = graph' at prep
  generalize decl : entry.proc = proc at prep
  obtain ⟨⟨g, lower, rfl⟩, closed, hit, caps, results⟩ := prep
  simp only [prepareHostEntry, Proc.withHostExit_eq, lower, closed, Machine.findProc, hit, caps, results,
    bind, Except.bind, pure, Except.pure] at make
  cases make
  simp only [Vive.Core.HostEntry.report]
  rw [dropLiterals]
  cases stop with
  | fault msg =>
    constructor
    · intro eq; cases eq; exact ⟨.fault, rfl, rfl, rfl, rfl, rfl⟩
    · intro h; cases report; rcases h with ⟨status, rfl, rfl, rfl, rfl, rfl⟩; cases status; rfl
  | returned ok slots =>
    cases ok
    · constructor
      · intro eq; cases eq; exact ⟨.refusal, rfl, rfl, rfl, rfl, rfl⟩
      · intro h; cases report; rcases h with ⟨status, rfl, rfl, rfl, rfl, rfl⟩; cases status; rfl
    · constructor
      · intro result
        obtain ⟨_, output, result⟩ := Result.bind_ok result
        cases result
        exact ⟨.success output, rfl, rfl, rfl, rfl, rfl⟩
      · intro h
        cases report
        rcases h with ⟨status, rfl, rfl, rfl, rfl, rfl⟩
        cases status with
        | success values =>
          rw [except_bind_ok_iff]
          exact ⟨_, values, rfl⟩

private theorem Prepared.behavior (prep : Prepared p name graph proc) :
    Behavior graph proc inputs fuel policy (runHostObserved p name inputs fuel policy) := by
  obtain ⟨e, made, rfl, rfl⟩ := prep.made
  simp only [runHostObserved, made, bind, Except.bind, Vive.Core.HostEntry.runObserved, Vive.Core.HostEntry.invokes made]
  constructor
  · intro report regions
    constructor
    · intro out
      obtain ⟨⟨args,m⟩, init, more⟩ := Result.bind_ok out
      obtain ⟨⟨s,z⟩, run, report⟩ := Result.bind_ok more
      exact ⟨args,m,s,z,(bound made).mp init,run,(reported made).mp report⟩
    · rintro ⟨args,m,s,z,init,run,out⟩
      simp only [(bound made).mpr init, run, (reported made).mpr out]
  · intro args m msg init failure
    simp only [(bound made).mpr init, failure]

theorem Prepared.invokes (prep : Prepared p name graph proc) :
    runHostObserved p name inputs fuel policy = .ok (report, regions) ↔
      Invocation graph proc inputs fuel policy report regions :=
  prep.behavior.report report regions

/-- Once binding succeeds, a diagnostic in the callable run is the
    diagnostic observed through the public entry. -/
theorem Prepared.diagnostic (prep : Prepared p name graph proc) (init : Initial graph proc.decl inputs args m)
    (failed : Scheduler.callable graph proc args policy fuel m = .error msg) :
    runHostObserved p name inputs fuel policy = .error msg :=
  prep.behavior.failed args m msg init failed

/-- The public runner produces exactly the reports of invocations with a
prepared entry, the declared input binding and a completed callable run. -/
theorem observed_iff {p : Checked} :
    runHostObserved p name inputs fuel policy = .ok (report, regions) ↔
      ∃ g q, Prepared p name g q ∧ Invocation g q inputs fuel policy report regions := by
  constructor
  · intro done
    obtain ⟨_, make, _⟩ := Result.bind_ok done
    obtain ⟨_,_, prep⟩ := prepared make
    exact ⟨_, _, prep, prep.invokes.mp done⟩
  · rintro ⟨_, _, prep, call⟩
    exact prep.invokes.mpr call

/-- The conditions for interpreting this typed graph on the sequential
    machine. A reached call has already been instantiated, and the
    physical tag word can encode every declared alternative. -/
structure Serial (g : Checked) (name : String) (n : Typing.Notes) : Prop where
  typed : Typing.WellTyped g name n
  dispatch : Typed.Dispatch g name n
  concrete : Typed.Instantiated g name n
  tags : Typed.WordTags g.records
  instructions : Typed.Sequential g name n
  ordinary : g.procs.any Capabilities.usesSchedule = false

theorem Serial.lowered (code : Typed.Lowered g) (typed : Typing.WellTyped g name n)
    (tags : Typed.WordTags g.records) (ordinary : Typed.Unscheduled g) : Serial g name n :=
  ⟨typed, code.dispatch typed, code.mono.instantiated typed, tags, code.sequential ordinary typed, ordinary⟩

theorem Prepared.serial (prep : Prepared p name g proc) (typed : Typing.WellTyped g name n)
    (mono : Typed.Monomorphic g) (keys : Typed.NoKeys g)
    (tags : Typed.WordTags g.records) (ordinary : Typed.Unscheduled g) : Serial g name n := by
  obtain ⟨_, done, rfl⟩ := prep.specialized
  exact .lowered ⟨mono, (Typed.MethodArity.specialized done).decline typed, keys⟩ typed tags ordinary

theorem Prepared.interned (prep : Prepared p name g proc) : ByteLiterals.Interned g := by
  obtain ⟨_, made, rfl⟩ := prep.specialized
  exact (lowerKeys_interned made).decline

theorem Prepared.forms (prep : Prepared p name g proc) (forms : RecordForms p.records) : RecordForms g.records := by
  obtain ⟨_, made, rfl⟩ := prep.specialized
  exact forms.lowered made

/-- Every prefix of the actual interpreter carries the original input
    interpretation and the types of resources minted since entry. -/
theorem Prepared.prefix_ (prep : Prepared p name g proc) (forms : RecordForms p.records)
    (serial : Serial g name n) (bound : Initial g proc.decl xs args m)
    (run : Provider.Prefix g policy oracle proc args m host f stack current state) :
    ∃ r, Typed.Later (context (table g xs)) r ∧ Typed.Stores r g m current ∧
      ∃ start, @Typed.Active r g name n policy f.proc start f.pc f.slots := by
  have layouts := prep.forms forms
  exact Typed.prefix_stores serial.typed serial.dispatch serial.concrete layouts serial.tags
    ((Typed.Internal.of_closed prep.closed).supplies _ _) (bound.stores prep.interned)
    prep.resolved (bound.inputs (host_products layouts) serial.typed prep.resolved) run

theorem Prepared.comparison (prep : Prepared p name g proc) (forms : RecordForms p.records)
    (serial : Serial g name n) (bound : Initial g proc.decl xs args m)
    (run : Provider.Prefix g policy oracle proc args m host f stack current state)
    (site : f.proc.code[f.pc]? = some (.step (.host (.textEq i j)) y z)) :
    Comparison g xs policy f.slots current i j := by
  obtain ⟨_, later, stored, _, active⟩ := prep.prefix_ forms serial bound run
  exact HostEntry.comparison bound later stored active serial.typed site

theorem Prepared.callable (prep : Prepared p name g proc) (forms : RecordForms p.records)
    (serial : Serial g name n) (bound : Initial g proc.decl xs args m) :
    Typed.Outcome g.records proc.decl (Scheduler.callable g proc args policy fuel m) := by
  have layouts := prep.forms forms
  have values := bound.inputs (host_products layouts) serial.typed prep.resolved
  have ready := Typed.execution_stores (policy := policy) (fuel := fuel) serial.typed serial.dispatch serial.concrete layouts serial.tags
    serial.instructions (Typed.Internal.of_closed prep.closed).calls (bound.stores prep.interned) prep.resolved values
  simpa [Scheduler.callable, serial.ordinary] using ready

inductive Response (g : Checked) (q : CheckedProc) (inputs : List HostInput) (policy : RunPolicy) (fuel : Nat) :
    Result (RunReport × Array ByteArray) → Prop where
  | exhausted : Response g q inputs policy fuel (.error "value execution exhausted its instruction fuel")
  | reported (run : Invocation g q inputs fuel policy report regions) : Response g q inputs policy fuel (.ok (report, regions))

/-- Every fuel budget produces either its exhaustion diagnostic or the
    complete public report. This includes allocation refusal and explicit
    fault. Each successful scalar read has its issued declaration type. -/
theorem Prepared.response (prep : Prepared p name g proc) (forms : RecordForms p.records)
    (serial : Serial g name n) (bound : Initial g proc.decl xs args m) :
    Response g proc xs policy fuel (runHostObserved p name xs fuel policy) := by
  have outcome := prep.callable (policy := policy) (fuel := fuel) forms serial bound
  cases done : Scheduler.callable g proc args policy fuel m with
  | error msg =>
    rw [done] at outcome
    cases outcome
    rw [prep.diagnostic bound done]
    exact .exhausted
  | ok pair =>
    obtain ⟨stop, mem⟩ := pair
    rw [done] at outcome
    obtain ⟨report, regions, good⟩ := report_ready prep.signature outcome
    have call : Invocation g proc xs fuel policy report regions := ⟨args, m, stop, mem, bound, done, good⟩
    rw [prep.invokes.mpr call]
    exact .reported call

theorem file_response (compiled : Vive.Compiler.fromFiles files = .ok p) (prep : Prepared p name g proc)
    (serial : Serial g name n) (bound : Initial g proc.decl xs args m) :
    Response g proc xs policy fuel (runHostObserved p name xs fuel policy) :=
  prep.response (Vive.Compiler.file_forms compiled) serial bound

theorem source_response (compiled : Vive.Compiler.fromSource text = .ok p) (prep : Prepared p name g proc)
    (serial : Serial g name n) (bound : Initial g proc.decl xs args m) :
    Response g proc xs policy fuel (runHostObserved p name xs fuel policy) :=
  prep.response (Vive.Compiler.source_forms compiled) serial bound

/-- Public progress requires only input data of the declared types.
    The shape of the interpreter slots, ordered region table and initial
    store all follow from the host binding. -/
theorem run_typed (prep : Prepared p name g proc) (forms : RecordForms p.records)
    (serial : Serial g name n) (values : ValidInputs g.records proc.decl.args xs) :
    Response g proc xs policy fuel (runHostObserved p name xs fuel policy) := by
  obtain ⟨_, _, bound⟩ := (initial_iff g proc.decl).mpr values
  exact prep.response forms serial bound

theorem run_files (compiled : Vive.Compiler.fromFiles files = .ok p) (prep : Prepared p name g proc)
    (serial : Serial g name n) (values : ValidInputs g.records proc.decl.args xs) :
    Response g proc xs policy fuel (runHostObserved p name xs fuel policy) :=
  run_typed prep (Vive.Compiler.file_forms compiled) serial values

theorem Serial.image (h : Execution.Image g name) (typed : Typing.WellTyped g name n)
    (tags : Typed.WordTags g.records) (ordinary : Typed.Unscheduled g) :
    Serial g name n :=
  ⟨typed, h.dispatch typed, (h.code.executable typed).instantiated, tags,
    (h.code.executable typed).sequential typed ordinary, ordinary⟩

/-- A freshly named file selection and the public host runner force the
    same specialization. The host then applies assembly refusal. -/
theorem Prepared.generated {files : Vive.Source.Files} {t : Surface.Translation files name}
    (prep : Prepared t.input name graph proc) (fresh : t.selected.named ≠ []) :
    graph = t.selected.graph.declineAssembly := by
  have forced := Checked.reachableNamed_forced t.selected.reachableNamed fresh
  obtain ⟨_,done,rfl⟩ := prep.specialized
  rw [Except.ok.inj (done.symm.trans forced)]

theorem run_generated {files : Vive.Source.Files} (t : Surface.Translation files name)
    (fresh : t.selected.named ≠ []) (helpers : Correspondence.Selection.ResolvedProgram t.selected.selection.keys.library)
    (made : prepareHostEntry t.input name = .ok e) (typed : Typing.WellTyped e.program name n)
    (tags : Typed.WordTags e.program.records) (ordinary : Typed.Unscheduled e.program)
    (values : ValidInputs e.program.records e.proc.decl.args xs) :
    Response e.program e.proc xs policy fuel (runHostObserved t.input name xs fuel policy) := by
  have prep := Prepared.checked made
  have same := prep.generated fresh
  have selected := (Execution.Image.translation t helpers).decline (same ▸ typed)
  rw [← same] at selected
  exact run_files t.loaded prep (.image selected typed tags ordinary) values

/-- Every ID in the owner count occurs once in the release stream. Release
order may differ from creation order. No live capacity remains at the host. -/
def Accounted (report : RunReport) : Prop :=
  report.ownersReleased.toList.Perm (List.range report.ownersCreated) ∧ report.elementsHeld = 0

private theorem Reported.accounted (seen : Reported graph d stop final report regions)
    (bound : Initial graph d inputs args initial) (input : FrameOccupancy.Composition.Inputs graph.records d args)
    (signature : NonOwning graph.records d)
    (exit : Execution.TypedExit graph.records d args initial (Correspondence.Link.outcome stop) final) :
    Accounted report := by
  obtain ⟨released, _, held⟩ := exit.releases input signature
  obtain ⟨_, _, rfl⟩ := bound
  unfold Accounted
  rw [seen.released, seen.issued, seen.held]
  exact ⟨by simpa [Execution.newReleases, List.range_eq_range'] using released, held⟩

theorem Serial.accounting (h : Serial g name n) (forms : RecordForms g.records)
    (local_ : Typed.Accounting.NoPools g name n) : Typed.Accounting.Program g name n :=
  ⟨h.typed,h.dispatch,h.concrete,forms,h.tags,local_⟩

/-- Every report of the public sequential runner accounts for the owners
    issued during the invocation. The binding supplies the input proof,
    and the selected procedure's typing supplies the transfers. -/
theorem Prepared.accounts (prep : Prepared p name g proc) (law : Typed.Accounting.Program g name n)
    (ordinary : Typed.Unscheduled g)
    (done : runHostObserved p name inputs fuel policy = .ok (report,regions)) : Accounted report := by
  obtain ⟨_,_,_,_,bound,run,seen⟩ := prep.invokes.mp done
  have input := bound.typed (host_products law.forms) law.typed prep.resolved
  exact seen.accounted bound input prep.nonOwning
    (Execution.typedCallable law prep.resolved prep.concrete input (by rw [bound.free]; omega) ordinary run)

/-- At every fuel budget, a valid host input yields either the fuel
    diagnostic or a return, refusal or fault with a complete ledger. -/
theorem run_accounted (compiled : Vive.Compiler.fromFiles files = .ok p) (prep : Prepared p name g proc)
    (serial : Serial g name n) (local_ : Typed.Accounting.NoPools g name n)
    (values : ValidInputs g.records proc.decl.args xs) :
    runHostObserved p name xs fuel policy = .error "value execution exhausted its instruction fuel" ∨
      ∃ report regions, runHostObserved p name xs fuel policy = .ok (report,regions) ∧
        Invocation g proc xs fuel policy report regions ∧ Accounted report := by
  have law := serial.accounting (prep.forms (Vive.Compiler.file_forms compiled)) local_
  have response := run_files (fuel := fuel) (policy := policy) compiled prep serial values
  cases done : runHostObserved p name xs fuel policy <;> rw [done] at response
  · cases response; exact .inl rfl
  · cases response with
    | reported h => exact .inr ⟨_,_,rfl,h,prep.accounts law serial.ordinary done⟩

/-- For a typed graph with declared host products and a certificate for
the selected runner, the public report accounts for all allocated owners.
This holds on success, refusal and explicit fault. -/
theorem receipts (lowered : lowerKeys p name = .ok g)
    (types : Typing.WellTyped g.declineAssembly name notes) (forms : HostProducts g.declineAssembly.records)
    (checks : ProofReport.EntryChecks g.declineAssembly name) (covered : Covers checks)
    (done : runHostObserved p name inputs fuel policy = .ok (report, regions)) :
    Accounted report := by
  obtain ⟨graph, proc, prep, args, initial, stop, final, bound, run, seen⟩ := observed_iff.mp done
  obtain ⟨other, lower, rfl⟩ := prep.specialized
  cases Except.ok.inj (lower.symm.trans lowered)
  have input := bound.typed forms types prep.resolved
  have exit := Execution.callable checks covered prep.resolved input (by rw [bound.free]; omega) run
  exact seen.accounted bound input prep.nonOwning exit.typed


/-- Host product layouts follow from parsing the supplied files and survive
specialization. Receipt accounting applies to every input list and every
report of the certified entry. -/
theorem file_receipts (compiled : Vive.Compiler.fromFiles files = .ok p)
    (lowered : lowerKeys p name = .ok g) (types : Typing.WellTyped g.declineAssembly name notes)
    (checks : ProofReport.EntryChecks g.declineAssembly name) (covered : Covers checks)
    (done : runHostObserved p name inputs fuel policy = .ok (report, regions)) :
    Accounted report :=
  receipts lowered types ((file_products compiled).lowered lowered) checks covered done

theorem source_receipts (compiled : Vive.Compiler.fromSource text = .ok p)
    (lowered : lowerKeys p name = .ok g) (types : Typing.WellTyped g.declineAssembly name notes)
    (checks : ProofReport.EntryChecks g.declineAssembly name) (covered : Covers checks)
    (done : runHostObserved p name inputs fuel policy = .ok (report, regions)) :
    Accounted report :=
  receipts lowered types ((source_products compiled).lowered lowered) checks covered done

end ViveProofs.HostEntry
