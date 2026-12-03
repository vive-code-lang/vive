-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Prefix

/-! Derive an activation invariant on the actual sequential interpreter.
    A local call proves the invariant at its entry and a resumption rule
    for any return satisfying the invariant. Suspended callers compose these
    rules, including across recursive calls. -/
namespace Vive.Core.Reference.Provider

/-- An ordinary execution can be observed under every provider. -/
theorem Prefix.of_reachable (h : Reachable p policy root args initial proc pc slots) :
    ∃ stack m, Prefix p policy oracle root args initial host ⟨proc, pc, slots⟩ stack m host := by
  obtain ⟨stack, m, run⟩ := h
  refine ⟨stack, m, ?_⟩
  generalize frame : (Machine.Frame.mk proc pc slots) = f at run ⊢
  clear frame
  induction run with
  | entry => exact .begin
  | step _ ran ih => exact .next ih (.ordinary ran)

theorem closed_supplies : Supplies p (closed (σ := σ)) supply :=
  fun _ _ _ _ _ _ _ _ _ _ reply => reply.elim

/-- Relate the initial and current slots of one activation at its PC. -/
abbrev Invariant := CheckedProc → Slots → Nat → Slots → Prop

def Invariant.Exit (holds : Invariant) (q : CheckedProc) (start : Slots) (ok : Bool) (s : Slots) :=
  ∃ pc, holds q start pc s ∧ q.code[pc]? = some (.ret ok)

structure Simulation (p : Checked) (policy : RunPolicy) (supply : Supply) (holds : Invariant) : Prop where
  jump : ∀ {q input pc s dst}, holds q input pc s → q.code[pc]? = some (.jump dst) → holds q input dst s
  op : ∀ {q input pc s op y n mem out}, holds q input pc s → q.code[pc]? = some (.step op y n) →
    runOp policy s mem op = .ok out → holds q input (if out.ok then y else n) out.slots
  preflight : ∀ {q input pc s name ts args w ws y n}, holds q input pc s →
    q.code[pc]? = some (.step (.call name ts args (w :: ws)) y n) →
    prepareCall s args (w :: ws) = .ok none → holds q input n s
  call : ∀ {q input pc s name ts args ws y n values parents target}, holds q input pc s →
    q.code[pc]? = some (.step (.call name ts args ws) y n) →
    prepareCall s args ws = .ok (some (values, parents)) →
    p.procs.find? (·.decl.name == name) = some target → target.decl.nativeLeaf.isSome = false →
    holds target (entrySlots target values) 0 (entrySlots target values) ∧
      ∀ ok result, holds.Exit target (entrySlots target values) ok result →
        holds q input (if ok then y else n) (restoreArgs (moveArgs s args) args (restoreParents parents result))
  foreign : ∀ {q input pc s name ts args ws y n values parents target leaf ok result}, holds q input pc s →
    q.code[pc]? = some (.step (.call name ts args ws) y n) →
    prepareCall s args ws = .ok (some (values, parents)) →
    p.procs.find? (·.decl.name == name) = some target → target.decl.nativeLeaf = some leaf →
    supply target.decl values ok result →
    holds q input (if ok then y else n) (restoreArgs (moveArgs s args) args (restoreParents parents result))

namespace Simulation

variable {holds : Invariant}

private def Resumes (holds : Invariant) (root : CheckedProc) (initial : Slots) (q : CheckedProc) (input : Slots) :
    List Machine.Continuation → Prop
  | [] => q = root ∧ input = initial
  | k :: rest => ∀ ok slots, holds.Exit q input ok slots → ∃ caller,
      holds k.caller.proc caller (if ok then k.yes else k.no)
        (restoreArgs k.caller.slots k.args (restoreParents k.parents slots)) ∧
      Resumes holds root initial k.caller.proc caller rest

private def State (holds : Invariant) (root : CheckedProc) (initial : Slots) (f : Machine.Frame)
    (stack : List Machine.Continuation) :=
  ∃ input, holds f.proc input f.pc f.slots ∧ Resumes holds root initial f.proc input stack

private def Next (holds : Invariant) (root : CheckedProc) (initial : Slots) : Machine.Next → Prop
  | .next f stack _ => State holds root initial f stack
  | .stop (.returned ok slots) _ => holds.Exit root initial ok slots
  | .stop (.fault _) _ => True

private theorem step (sim : Simulation p policy supply holds) (given : Supplies p oracle supply)
    (h : State holds root initial f stack) (ran : Step p policy oracle f stack m host out final) :
    Next holds root initial out := by
  obtain ⟨input, active, suspended⟩ := h
  cases ran with
  | foreign invoke =>
    cases invoke with
    | dispatch site prepared found native answer =>
      exact ⟨_, sim.foreign active site prepared (resolved found) native (given _ _ _ found native _ _ _ _ _ answer),
        suspended⟩
  | ordinary move =>
    cases InstructionStep.observed move with
    | fault _ => trivial
    | jump site => exact ⟨_, sim.jump active site, suspended⟩
    | op site raw => exact ⟨_, sim.op active site raw, suspended⟩
    | refused site no => exact ⟨_, sim.preflight active site no, suspended⟩
    | call site prepared found ordinary =>
      obtain ⟨entered, resume⟩ := sim.call active site prepared found ordinary
      exact ⟨_, entered, fun ok result exit => ⟨_, resume ok result exit, suspended⟩⟩
    | ret site =>
      cases stack with
      | nil =>
        obtain ⟨rfl, rfl⟩ := suspended
        exact ⟨_, active, site⟩
      | cons k rest => exact suspended _ _ ⟨_, active, site⟩

theorem prefix_ (sim : Simulation p policy supply holds) (given : Supplies p oracle supply)
    (entered : holds root (entrySlots root args) 0 (entrySlots root args))
    (run : Prefix p policy oracle root args m host f stack mem state) :
    ∃ input, holds f.proc input f.pc f.slots := by
  have kept : State holds root (entrySlots root args) f stack := by
    induction run with
    | begin => exact ⟨_, entered, rfl, rfl⟩
    | next _ move ih => exact sim.step given ih move
  obtain ⟨start, valid, _⟩ := kept
  exact ⟨start, valid⟩

theorem returned (sim : Simulation p policy supply holds) (given : Supplies p oracle supply)
    (entered : holds root (entrySlots root args) 0 (entrySlots root args))
    (run : Execution p policy oracle (Machine.frame root args) [] m host (.returned ok result) mem state) :
    holds.Exit root (entrySlots root args) ok result := by
  have all {f stack m u out n v} (move : Execution p policy oracle f stack m u out n v)
      (valid : State holds root (entrySlots root args) f stack) :
      Next holds root (entrySlots root args) (.stop out n) := by
    induction move with
    | stop last => exact sim.step given valid last
    | next first _ ih => exact ih (sim.step given valid first)
  exact all run ⟨_, entered, rfl, rfl⟩

end Simulation
end Vive.Core.Reference.Provider
