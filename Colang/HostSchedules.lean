import Colang.HostLanguageLaws

/-! Any finite schedule of the erased host may suspend during input/output,
    wait for a join, or reach a return. Replay speaks about the actual running
    host state in each case. A completed procedure with final exits owns no
    pending worker or unreleased resource. -/

namespace Colang.HostLanguage

def currentData : State → Data
  | .active _ _ x | .returned _ x => x
  | .calling _ _ _ cut _ _ | .joining _ _ _ cut _ _ => nomatch cut

structure PrefixCustody (x : Data) : Prop where
  replay : Host.exec {} x.log = some x.machine
  accounted : Host.Accounted x.machine
  unique : x.machine.live.Nodup
  pinned : Host.Pinned x.machine

private theorem represented_prefix (h : Represents t x) : PrefixCustody x :=
  ⟨h.log, h.accounted, (Host.exec_ledger (m := {}) List.nodup_nil (.refl _) h.log).1, Host.exec_pinned (by simp [Host.Pinned]) h.log⟩

/-- A prefix ending between two events in one instruction still retains each
    pending worker's backing storage. -/
theorem PrefixCustody.log_prefix (h : PrefixCustody x) (cut : x.log = prior ++ later) :
    ∃ m, Host.exec {} prior = some m ∧ m.live.Nodup ∧ Host.Accounted m ∧ Host.Pinned m := by
  have ran := h.replay
  rw [cut, Host.exec_append] at ran
  cases record : Host.exec {} prior with
  | none => simp [record] at ran
  | some m =>
    have ledger := Host.exec_ledger (m := {}) List.nodup_nil (.refl _) record
    exact ⟨m, rfl, ledger.1, ledger.2, Host.exec_pinned (by simp [Host.Pinned]) record⟩

structure ClosedCustody (x : Data) : Prop where
  released : x.machine.released.Perm x.machine.acquired
  live : x.machine.live = []
  joined : x.machine.pending = []
  settled : x.reason ≠ .waiting
  noSuspendedIO : x.pendingIO = none

private theorem represented_close (h : Represents .final x) : ClosedCustody x := by
  obtain ⟨live, joined, finished, noIO⟩ := h.localState
  exact ⟨by simpa [Host.Accounted, live] using h.accounted, live, joined, finished, noIO⟩

private theorem typed_prefix (h : Language.Typed rules model p d g outs s) :
    PrefixCustody (currentData s) := by
  induction h with
  | active _ _ rep | returned rep => exact represented_prefix rep
  | weaken _ _ ih => exact ih
  | calling | joining => exact Empty.elim ‹Cut›

/-- The source of a program can be arbitrary. Its entry supplies the initial
    representation and its inferred exit describes what every return holds. -/
theorem checked_program_schedules (closed : Host.Resource → Bool) {p : List Proc}
    (checked : Language.check rules p = true) (found : p[f]? = some dec)
    (entry : Represents dec.entry x) (turns : List (Language.Turn Event)) :
    ∃ s, Language.run (runtime closed) (Language.erase p) (.active f 0 x) () turns = some (s,()) ∧
      PrefixCustody (currentData s) ∧
      ∀ b y, s.result? = some (b,y) → Represents (Language.pick dec.exits b) y := by
  obtain ⟨s,⟨⟩,ran,typed,_,returned⟩ := Language.checked_run (laws closed) checked found
    (d := ()) (g := ()) entry True.intro turns
  exact ⟨s, ran, typed_prefix typed, returned⟩

private theorem compile_entry (p : Host.Program) :
    ∃ dec, (compile p)[1]? = some dec ∧ dec.entry = .ready [] ∧ dec.exits = (.final,.final) := by
  cases p with
  | nil => exact ⟨_,rfl,rfl,rfl⟩
  | cons c cs =>
    refine ⟨cmdProc [] c 2, rfl, ?_, ?_⟩ <;> cases c <;> rfl

theorem checked_host_schedules (p : Host.Program) (checked : Language.check rules (compile p) = true)
    (closed : Host.Resource → Bool) (turns : List (Language.Turn Event)) :
    ∃ s, Language.run (runtime closed) (Language.erase (compile p)) (.active 1 0 {}) () turns =
        some (s,()) ∧ PrefixCustody (currentData s) ∧
        ∀ b y, s.result? = some (b,y) → ClosedCustody y := by
  obtain ⟨dec,found,enter,exit⟩ := compile_entry p
  have start : Represents dec.entry {} := by
    rw [enter]
    exact ⟨.refl _,rfl,rfl,rfl,by decide,rfl⟩
  obtain ⟨s,ran,observed,returned⟩ := checked_program_schedules closed checked found start turns
  refine ⟨s,ran,observed,fun b y done => represented_close ?_⟩
  simpa [exit, Language.pick] using returned b y done

theorem batch_schedules (closed : Host.Resource → Bool) (turns : List (Language.Turn Event)) :
    ∃ s, Language.run (runtime closed) (Language.erase (compile Host.batch))
        (.active 1 0 {}) () turns = some (s,()) ∧ PrefixCustody (currentData s) ∧
        ∀ b y, s.result? = some (b,y) → ClosedCustody y :=
  checked_host_schedules Host.batch batch_checked closed turns

end Colang.HostLanguage
