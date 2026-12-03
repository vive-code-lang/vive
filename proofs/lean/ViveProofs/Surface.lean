-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Frontend
import ViveProofs.Surface.Steps
import Vive.Core.Reference.Provider.Prefix

/-! Finite observations of a program during Surface lowering. The selected
    definitions may be recursive and the provider may be nondeterministic.
    An observation records each operation, return or fault and the entire
    data state immediately afterwards. Unconditional jumps are silent. -/
namespace ViveProofs.Surface

open Vive.Core Vive.Core.Reference Vive.Core.Reference.Machine
open Vive.Compiler.Correspondence

/-- Values suspended across a call, including the argument and window
    mappings through which the callee's result will be restored. -/
structure Caller where
  slots : Slots
  args : List Nat
  parents : List (Nat × ByteView)

def caller (k : Continuation) : Caller := ⟨k.caller.slots, k.args, k.parents⟩

inductive Snapshot where
  | active (slots : Slots) (saved : List Caller) (mem : Memory)
  | finished (outcome : Option (Bool × Slots)) (mem : Memory)

/-- Calls, local slot values and memory are visible on a live machine.
    A normal return preserves the exit bit and slots. A fault preserves
    its final memory after unwind. Source and linked PCs may differ. -/
def snapshot : Next → Snapshot
  | .next f ks m => .active f.slots (ks.map caller) m
  | .stop r m => .finished (Link.outcome r) m

structure Event (σ : Type) where
  action : Action
  after : Snapshot
  provider : σ

def record (instr : Option Instr) (next : Next) (host : σ) (rest : List (Event σ)) : List (Event σ) :=
  match action instr with
  | some op => ⟨op, snapshot next, host⟩ :: rest
  | none => rest

/-- Any finite sequence of steps of the actual reference machine. The
    empty path lets execution stop between any two instructions. -/
inductive Path (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) :
    Next → σ → List (Event σ) → Next → σ → Prop where
  | nil : Path p policy oracle q state [] q state
  | step (first : Provider.Step p policy oracle f ks m initial next mid)
      (tail : Path p policy oracle next mid trace last final) :
      Path p policy oracle (.next f ks m) initial (record f.proc.code[f.pc]? next mid trace) last final

/-- Erasing the event list leaves precisely a prefix or a completed
    execution in the compiler's existing operational semantics. -/
def Reaches (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (proc : CheckedProc) (args : Slots) (m : Memory) (host : σ) : Next → σ → Prop
  | .next f ks mem, state => Provider.Prefix p policy oracle proc args m host f ks mem state
  | .stop result mem, state => Provider.Execution p policy oracle (frame proc args) [] m host result mem state

private theorem complete (before : Provider.Prefix p policy oracle proc args m host f ks mem state)
    (rest : Provider.Execution p policy oracle f ks mem state result out final) :
    Provider.Execution p policy oracle (frame proc args) [] m host result out final := by
  induction before with
  | begin => exact rest
  | next _ step ih => exact ih (.next step rest)

theorem Reaches.step (before : Reaches p policy oracle proc args m host (.next f ks mem) state)
    (step : Provider.Step p policy oracle f ks mem state next final) :
    Reaches p policy oracle proc args m host next final := by
  cases next with
  | next => exact Provider.Prefix.next before step
  | stop => exact complete before (.stop step)

theorem Path.reached (path : Path p policy oracle node initial trace last final)
    (before : Reaches p policy oracle proc args m host node initial) :
    Reaches p policy oracle proc args m host last final := by
  induction path with
  | nil => exact before
  | step first _ ih => exact ih (before.step first)

private theorem Path.ofPrefix (before : Provider.Prefix p policy oracle proc args m host f ks mem state)
    (rest : Path p policy oracle (.next f ks mem) state trace last final) :
    ∃ events, Path p policy oracle (.next (frame proc args) [] m) host events last final := by
  induction before generalizing trace with
  | begin => exact ⟨_, rest⟩
  | next _ step ih => exact ih (.step step rest)

private theorem Path.ofExecution (run : Provider.Execution p policy oracle f ks m host result mem final) :
    ∃ trace, Path p policy oracle (.next f ks m) host trace (.stop result mem) final := by
  induction run with
  | stop step => exact ⟨_, .step step .nil⟩
  | next first _ ih => obtain ⟨_, rest⟩ := ih; exact ⟨_, .step first rest⟩

theorem reaches_iff :
    Reaches p policy oracle proc args m host last final ↔
      ∃ trace, Path p policy oracle (.next (frame proc args) [] m) host trace last final := by
  constructor
  · intro h
    cases last with
    | next => exact Path.ofPrefix h .nil
    | stop => exact Path.ofExecution h
  · rintro ⟨_, path⟩
    exact path.reached Provider.Prefix.begin

/-- The observable behavior of a concrete root over any finite path. -/
def Traces (p : Checked) (name : String) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (args : Slots) (memory : Memory) (host : σ) (trace : List (Event σ)) (after : Snapshot)
    (final : σ) : Prop :=
  ∃ proc next, p.findProc? name = some proc ∧
    Path p policy oracle (.next (frame proc args) [] memory) host trace next final ∧ snapshot next = after

private theorem callers_eq (s : Alignment.Stack p q names a b ks ls) :
    ks.map caller = ls.map caller := by
  induction s with
  | nil => rfl
  | push _ _ _ ih => simp [caller, ih]

theorem snapshot_eq (h : Alignment.Related p q names left right) :
    snapshot left = snapshot right := by
  cases h with
  | stop same => simp [snapshot, same]
  | next site stack => simp [snapshot, callers_eq stack]

theorem Path.prepend (n : Nat)
    (h : Path p policy oracle (.next ⟨b, Alignment.skip b n j, slots⟩ ls m) host trace last final) :
    Path p policy oracle (.next ⟨b, j, slots⟩ ls m) host trace last final := by
  induction n generalizing j with
  | zero => exact h
  | succ k ih =>
    simp only [Alignment.skip] at h
    split at h
    · rename_i dst hit
      have jump : Provider.Step p policy oracle ⟨b, j, slots⟩ ls m host (.next ⟨b, dst, slots⟩ ls m) host :=
        jumpStep hit
      simpa [hit, record, action] using Path.step jump (ih h)
    · exact h

/-- Extend a related pair of suspended computations across an arbitrary
    finite path, retaining the correspondence at the new endpoints. -/
theorem Path.transfers (lookup : ∀ n ∈ names, Alignment.Covered p q names n)
    (h : Path p policy oracle left initial trace last final)
    (pair : Alignment.Related p q names left right) :
    ∃ other, Path q policy oracle right initial trace other final ∧ Alignment.Related p q names last other := by
  induction h generalizing right with
  | nil => exact ⟨_, .nil, pair⟩
  | step first _ ih =>
    cases pair with
    | @next a b i j slots ks ls mem site stack =>
      by_cases h : ∃ dst, a.code[i]? = some (.jump dst)
      · obtain ⟨dst, hit⟩ := h
        obtain ⟨rfl, rfl⟩ := stepJump hit first
        simpa [hit, record, action] using ih (.next (site.jump hit) stack)
      · have nonjump := fun dst hit => h ⟨dst, hit⟩
        obtain ⟨_, step, same⟩ := site.advance lookup stack first nonjump
        obtain ⟨other, rest, related⟩ := ih same
        refine ⟨other, Path.prepend b.code.size ?_, related⟩
        have ran := Path.step step rest
        simp only [record, action_eq site nonjump, snapshot_eq same]
        exact ran

private theorem transfers (cert : Alignment.Certificate p q root)
    (local_ : (p.findProc? root).any (·.decl.nativeLeaf.isNone) = true)
    (h : Traces p root policy oracle args m initial trace after final) :
    Traces q root policy oracle args m initial trace after final := by
  obtain ⟨proc, _, found, ran, rfl⟩ := h
  obtain ⟨a, b, left, right, pair⟩ := cert.lookup root cert.rootMem
  cases Option.some.inj (found.symm.trans left)
  simp only [found, Option.any_some, Option.isNone_iff_eq_none] at local_
  have same : Alignment.Related p q cert.names (.next (frame proc args) [] m) (.next (frame b args) [] m) := by
    unfold frame
    rw [←Link.entrySlots_eq pair.header.1]
    exact .next (pair.enter local_) .nil
  obtain ⟨other, rest, rel⟩ := Path.transfers cert.lookup ran same
  exact ⟨b, other, right, rest, (snapshot_eq rel).symm⟩

private theorem aligned_iff (forward : Alignment.Certificate p q root) (backward : Alignment.Certificate q p root)
    (local_ : (q.findProc? root).any (·.decl.nativeLeaf.isNone) = true) :
    Traces p root policy oracle args m initial trace after final ↔
      Traces q root policy oracle args m initial trace after final := by
  obtain ⟨a, b, left, right, pair⟩ := forward.lookup root forward.rootMem
  have original : (p.findProc? root).any (·.decl.nativeLeaf.isNone) = true := by
    simpa only [left, right, Option.any_some, pair.header.2.1] using local_
  exact ⟨transfers forward original, transfers backward local_⟩

/-- Interpreting selected workers from the original declarations and
    method bindings gives exactly the finite traces of their linked graph. -/
theorem selected_trace_iff (v : Selection.Validation src linked graph named root) :
    Traces v.meaning root policy oracle args m initial trace after final ↔
      Traces graph root policy oracle args m initial trace after final :=
  aligned_iff v.forward v.backward v.local_

/-- Expansion and linked Core have identical finite observations under
    a common run policy and provider oracle. This includes every prefix
    of recursive calls, every provider effect, and completed returns or
    faults. Observations erase PCs, unconditional jumps and fault sites. -/
theorem trace_iff {v : Selection.Validation src linked graph named root} (cert : Whole.Certificate catalog v) :
    Traces cert.meaning root policy oracle args m initial trace after final ↔
      Traces graph root policy oracle args m initial trace after final :=
  aligned_iff cert.forward cert.backward v.local_

/-- The whole-program query also certifies an invocation of any selected
    local helper directly. Its recursive calls still resolve in the same
    global worker tables. -/
theorem Selected.worker_traces (s : Selected input src catalog root)
    (found : s.graph.findProc? name = some q) (local_ : q.decl.nativeLeaf = none) :
    Traces s.whole.meaning name policy oracle args m initial trace after final ↔
      Traces s.graph name policy oracle args m initial trace after final := by
  obtain ⟨left, right⟩ := s.covered found
  apply aligned_iff ⟨_, left, s.whole.forward.lookup⟩ ⟨_, right, s.whole.backward.lookup⟩
  simp only [found, Option.any_some, local_, Option.isNone_none]

end ViveProofs.Surface
