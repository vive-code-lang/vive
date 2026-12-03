-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution
import ViveProofs.HostEntry.Arguments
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
  capabilities : Capabilities.checkCallable graph = .ok ()
  signature : proc.decl.hostEntryResults (byteSlices := true) = .ok (vacantParams proc.decl.args.zipIdx)

private theorem success {action : Result α} {f : α → Result β} :
    (action >>= f) = .ok out ↔ ∃ x, action = .ok x ∧ f x = .ok out := by
  cases action <;> simp [bind, Except.bind]

private theorem checkedSignature {d : Proc} (checked : d.hostEntryResults (byteSlices := true) = .ok outputs) :
    d.hostEntryResults (byteSlices := true) = .ok (vacantParams d.args.zipIdx) ∧ NonOwning records d := by
  have result := checked
  unfold Proc.hostEntryResults at checked
  obtain ⟨_, _, checked⟩ := Result.bind_ok checked
  split at checked
  · rename_i valid
    simp only [Bool.false_and, Bool.or_false, Bool.and_eq_true, List.all_eq_true] at valid
    split at checked
    · cases checked
    cases checked
    refine ⟨result, List.all_eq_true.mpr ?_⟩
    intro s hit
    have ok := valid.2 s hit
    simp only [Ty.isMemoryView, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
    cases kind : s.ty <;> simp [kind, Ty.intDomain?, Ty.isByteView, Ty.isHostBorrow] at ok
    all_goals try rfl
    case integer d =>
      simp only [FrameOccupancy.Composition.layout, FrameOccupancy.Composition.Layout.integer]
      split <;> rfl
    case host tag => cases tag <;> rfl
  · split at checked <;> cases checked

theorem Prepared.nonOwning (prep : Prepared p name graph proc) : NonOwning graph.records proc.decl :=
  (checkedSignature prep.signature).2

private theorem prepared (make : prepareHostEntry p name = .ok entry) :
    ∃ graph proc, Prepared p name graph proc := by
  unfold prepareHostEntry at make
  obtain ⟨g, lower, make⟩ := Result.bind_ok make
  simp only [pure_bind] at make
  split at make
  · cases make
  · rename_i closed
    obtain ⟨proc, found, make⟩ := Result.bind_ok make
    obtain ⟨_, caps, make⟩ := Result.bind_ok make
    obtain ⟨_, result, _⟩ := Result.bind_ok make
    exact ⟨g.declineAssembly, proc, ⟨g, lower, rfl⟩, Option.eq_none_iff_forall_not_mem.mpr closed,
      by simpa using Provider.resolved found, caps, (checkedSignature (records := g.records) result).1⟩

/-- Scalar slots that start vacant and become live on success, in declaration order. -/
def resultValues (d : Proc) (slots : Slots) : Result (List (String × UInt64)) :=
  ((vacantParams d.args.zipIdx).filter (fun (s, _) => d.liveOnExit true s)).mapM
    fun (s, i) => do return (s.name, ← readInteger slots (.reg i))

inductive Status (d : Proc) : Stop → Bool → List (String × UInt64) → Option String → Prop where
  | success (outputs : resultValues d slots = .ok xs) : Status d (.returned true slots) true xs none
  | refusal : Status d (.returned false slots) false [] none
  | fault : Status d (.fault msg) false [] (some msg)

/-- The host sees the machine's counts, ordered receipts and external byte
regions at the time it stopped. Only a success publishes scalar results. -/
structure Reported (graph : Checked) (d : Proc) (stop : Stop) (final : Memory)
    (report : RunReport) (regions : Array ByteArray) : Prop where
  status : Status d stop report.ok report.outputs report.fault
  attempts : report.allocationsAttempted = final.attempts
  issued : report.ownersCreated = final.owners
  released : report.ownersReleased = final.released
  held : report.elementsHeld = final.held
  external : regions = final.regions.drop graph.byteData.size

theorem Reported.fault_iff (h : Reported g d stop final report regions) :
    report.fault = some msg ↔ stop = .fault msg := by
  cases report
  cases h.status <;> simp

/-- The run starts from the declared inputs and returns the report of the selected call. -/
def Invocation (graph : Checked) (proc : CheckedProc) (inputs : List HostInput)
    (fuel : Nat) (policy : RunPolicy) (report : RunReport) (regions : Array ByteArray) : Prop :=
  ∃ args initial stop final, Initial graph proc.decl inputs args initial ∧
    Scheduler.callable graph proc args policy fuel initial = .ok (stop, final) ∧
    Reported graph proc.decl stop final report regions

private theorem invokeLoop {graph : Checked} {proc : CheckedProc} {build : Result Arguments.State}
    {finish : Stop × Memory → Result (RunReport × Array ByteArray)}
    (built : ∀ st, build = .ok st ↔ ∃ args added,
      Arguments graph.records proc.decl.args inputs graph.byteData.size args added ∧
      st = ⟨args.toArray, graph.byteData.map ByteArray.mk ++ added, []⟩)
    (reported : ∀ stop final, finish (stop, final) = .ok (report, regions) ↔
      Reported graph proc.decl stop final report regions) :
    (do
      let st ← build
      let out ← Scheduler.callable graph proc st.fst policy fuel {regions := st.snd.fst}
      finish out) = .ok (report, regions) ↔ Invocation graph proc inputs fuel policy report regions := by
  rw [success]
  constructor
  · rintro ⟨st, bound, call⟩
    obtain ⟨args, added, inputs, rfl⟩ := (built st).mp bound
    obtain ⟨⟨stop, final⟩, ran, delivered⟩ := Result.bind_ok call
    exact ⟨args.toArray, _, stop, final, ⟨added, by simpa using inputs, rfl⟩, ran, (reported ..).mp delivered⟩
  · rintro ⟨args, _, stop, final, ⟨added, inputs, rfl⟩, ran, delivered⟩
    refine ⟨_, (built _).mpr ⟨args.toList, added, inputs, rfl⟩, ?_⟩
    rw [success]
    exact ⟨_, by simpa using ran, (reported ..).mpr delivered⟩

private theorem dropLiterals (graph : Checked) (m : Memory) :
    (if graph.byteData.isEmpty then m.regions else m.regions.extract graph.byteData.size m.regions.size) =
      m.regions.drop graph.byteData.size := by
  split <;> simp_all

theorem Prepared.invokes (prep : Prepared p name graph proc) :
    runHostObserved p name inputs fuel policy = .ok (report, regions) ↔
      Invocation graph proc inputs fuel policy report regions := by
  obtain ⟨⟨g, lower, rfl⟩, closed, hit, caps, results⟩ := prep
  simp only [runHostObserved, prepareHostEntry, lower, closed, Machine.findProc, hit, caps, results,
    bind, Except.bind, pure, Except.pure]

  simp only [Vive.Core.HostEntry.runObserved]
  by_cases count : (proc.decl.args.filter Slot.live).length = inputs.length
  · simp only [count, beq_self_eq_true, ↓reduceIte, pure_bind]
    apply invokeLoop
    · intro st
      rw [Arguments.loop_iff (rs := g.declineAssembly.records) count.symm]
      · simp
      · intro s args mem xs notLive
        simp [notLive, pure, Except.pure, bind, Except.bind]
      · intro s args mem x xs out live
        simp only [live, ↓reduceIte]
        cases h : bindHostInput g.declineAssembly s.ty x mem with
        | error why =>
          simp only [Except.mapError, bind, Except.bind, reduceCtorEq, false_iff]
          rintro ⟨v, added, b, _⟩
          have := (bind_iff (p := g.declineAssembly)).mpr ⟨added, b, rfl⟩
          rw [h] at this
          cases this
        | ok result =>
          obtain ⟨v, next⟩ := result
          simp only [Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
          constructor
          · rintro rfl
            obtain ⟨added, b, rfl⟩ := bind_iff.mp h
            exact ⟨_, _, b, rfl⟩
          · rintro ⟨w, added, b, rfl⟩
            have got := (bind_iff (p := g.declineAssembly)).mpr ⟨added, b, rfl⟩
            cases h.symm.trans got
            rfl
    · intro stop final
      dsimp only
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
              rw [success]
              exact ⟨_, values, rfl⟩
  · simp only [beq_iff_eq, count, ↓reduceIte, throw, MonadExceptOf.throw, bind, Except.bind, reduceCtorEq, false_iff]
    rintro ⟨_, _, _, _, ⟨_, bound, _⟩, _⟩
    exact count bound.arity.symm

/-- The public runner produces exactly the reports of invocations with a
prepared entry, the declared input binding and a completed callable run. -/
theorem observed_iff {p : Checked} :
    runHostObserved p name inputs fuel policy = .ok (report, regions) ↔
      ∃ g q, Prepared p name g q ∧ Invocation g q inputs fuel policy report regions := by
  constructor
  · intro done
    obtain ⟨_, make, _⟩ := Result.bind_ok done
    obtain ⟨g, q, prep⟩ := prepared make
    exact ⟨g, q, prep, prep.invokes.mp done⟩
  · rintro ⟨_, _, prep, call⟩
    exact prep.invokes.mpr call

/-- Every ID in the owner count occurs once in the release stream. Release
order may differ from creation order. No live capacity remains at the host. -/
def Accounted (report : RunReport) : Prop :=
  report.ownersReleased.toList.Perm (List.range report.ownersCreated) ∧ report.elementsHeld = 0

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
  obtain ⟨released, _, held⟩ := exit.releases input prep.nonOwning
  obtain ⟨_, _, rfl⟩ := bound
  unfold Accounted
  rw [seen.released, seen.issued, seen.held]
  exact ⟨by simpa [Execution.newReleases, List.range_eq_range'] using released, held⟩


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
