-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Prefix

/-! A call can allocate resources before it resumes its parent. An
    activation therefore justifies its return in any extension of the
    resource environment in which it began. -/
namespace Vive.Core.Reference.Provider

/-- Relate the initial and current slots of one activation at its PC. -/
abbrev Invariant := CheckedProc → Slots → Nat → Slots → Prop

def Invariant.Exit (holds : Invariant) (q : CheckedProc) (start : Slots) (ok : Bool) (s : Slots) :=
  ∃ pc, holds q start pc s ∧ q.code[pc]? = some (.ret ok)

structure World (ρ : Type) where
  later : ρ → ρ → Prop
  now : ∀ r, later r r
  trans : ∀ {r s t}, later r s → later s t → later r t
  valid : ρ → Memory → Prop
  holds : ρ → Invariant

namespace World
variable {w : World ρ}

def update (w : World ρ) (r : ρ) (mem : Memory) (q : CheckedProc) (input : Slots) (pc : Nat) (slots : Slots) :=
  ∃ t, w.later r t ∧ w.valid t mem ∧ w.holds t q input pc slots

structure Rules (w : World ρ) (p : Checked) (policy : RunPolicy) (oracle : Oracle σ) : Prop where
  jump : ∀ {r q input pc s dst}, w.holds r q input pc s → q.code[pc]? = some (.jump dst) → w.holds r q input dst s
  op : ∀ {r q input pc s op y n mem out}, w.holds r q input pc s → q.code[pc]? = some (.step op y n) →
    w.valid r mem → runOp policy s mem op = .ok out → w.update r out.mem q input (if out.ok then y else n) out.slots
  preflight : ∀ {r q input pc s name ts args first ws y n}, w.holds r q input pc s →
    q.code[pc]? = some (.step (.call name ts args (first :: ws)) y n) →
    prepareCall s args (first :: ws) = .ok none → w.holds r q input n s
  call : ∀ {r q input pc s name ts args ws y n values parents target m}, w.holds r q input pc s →
    q.code[pc]? = some (.step (.call name ts args ws) y n) →
    prepareCall s args ws = .ok (some (values, parents)) →
    p.procs.find? (·.decl.name == name) = some target → target.decl.nativeLeaf.isSome = false → w.valid r m →
    w.holds r target (entrySlots target values) 0 (entrySlots target values) ∧
      ∀ t, w.later r t → ∀ ok result, (w.holds t).Exit target (entrySlots target values) ok result →
        w.holds t q input (if ok then y else n) (restoreArgs (moveArgs s args) args (restoreParents parents result))
  foreign : ∀ {r q input pc s name ts args ws y n values parents target leaf m host out next},
    w.holds r q input pc s → q.code[pc]? = some (.step (.call name ts args ws) y n) →
    prepareCall s args ws = .ok (some (values, parents)) →
    Machine.findProc p name = .ok target → target.decl.nativeLeaf = some leaf →
    w.valid r m → oracle leaf values m host out next →
    w.update r out.mem q input (if out.ok then y else n)
      (restoreArgs (moveArgs s args) args (restoreParents parents out.slots))

private def Resumes (w : World ρ) (r : ρ) (root : CheckedProc) (initial : Slots) (q : CheckedProc) (input : Slots) :
    List Machine.Continuation → Prop
  | [] => q = root ∧ input = initial
  | k :: rest => ∀ t, w.later r t → ∀ ok slots, (w.holds t).Exit q input ok slots → ∃ caller,
      w.holds t k.caller.proc caller (if ok then k.yes else k.no)
        (restoreArgs k.caller.slots k.args (restoreParents k.parents slots)) ∧
      Resumes w t root initial k.caller.proc caller rest

private theorem Resumes.later (h : Resumes w r root initial q input stack) (ext : w.later r t) :
    Resumes w t root initial q input stack := by
  cases stack with
  | nil => exact h
  | cons => exact fun u future => h u (w.trans ext future)

private def State (w : World ρ) (start : ρ) (root : CheckedProc) (initial : Slots) (f : Machine.Frame)
    (stack : List Machine.Continuation) (mem : Memory) :=
  ∃ r, w.later start r ∧ w.valid r mem ∧
    ∃ input, w.holds r f.proc input f.pc f.slots ∧ Resumes w r root initial f.proc input stack

private def Next (w : World ρ) (start : ρ) (root : CheckedProc) (initial : Slots) : Machine.Next → Prop
  | .next f stack m => State w start root initial f stack m
  | .stop (.returned ok slots) m => ∃ r, w.later start r ∧ w.valid r m ∧ (w.holds r).Exit root initial ok slots
  | .stop (.fault _) _ => True

private theorem Rules.step (sim : Rules w p policy oracle) (h : State w start root initial f stack m)
    (ran : Step p policy oracle f stack m host out final) : Next w start root initial out := by
  obtain ⟨r, future, valid, input, active, saved⟩ := h
  cases ran with
  | foreign invoke =>
    cases invoke with
    | dispatch site prep found native answer =>
      obtain ⟨_, later, backed, next⟩ := sim.foreign active site prep found native valid answer
      exact ⟨_, w.trans future later, backed, _, next, saved.later later⟩
  | ordinary move =>
    cases InstructionStep.observed move with
    | fault _ => trivial
    | jump site => exact ⟨r, future, valid, _, sim.jump active site, saved⟩
    | op site raw =>
      obtain ⟨_, later, backed, next⟩ := sim.op active site valid raw
      exact ⟨_, w.trans future later, backed, _, next, saved.later later⟩
    | refused site no => exact ⟨r, future, valid, _, sim.preflight active site no, saved⟩
    | call site prep found ordinary =>
      obtain ⟨entered, resume⟩ := sim.call active site prep found ordinary valid
      exact ⟨r, future, valid, _, entered, fun t ext ok result h => ⟨_, resume t ext ok result h, saved.later ext⟩⟩
    | ret site =>
      cases stack with
      | nil =>
        obtain ⟨rfl, rfl⟩ := saved
        exact ⟨r, future, valid, _, active, site⟩
      | cons k rest => exact ⟨r, future, valid, saved r (w.now r) _ _ ⟨_, active, site⟩⟩

private theorem Rules.tracks (sim : Rules w p policy oracle) (valid : w.valid start m)
    (entered : w.holds start root (entrySlots root args) 0 (entrySlots root args))
    (run : Prefix p policy oracle root args m host f stack mem state) :
    State w start root (entrySlots root args) f stack mem := by
  induction run with
  | begin => exact ⟨_, w.now _, valid, _, entered, rfl, rfl⟩
  | next _ move ih => exact sim.step ih move

theorem Rules.atRoot (sim : Rules w p policy oracle) (valid : w.valid start m)
    (entered : w.holds start root (entrySlots root args) 0 (entrySlots root args))
    (run : Prefix p policy oracle root args m host f [] mem state) :
    ∃ r, w.later start r ∧ w.valid r mem ∧ f.proc = root ∧ w.holds r root (entrySlots root args) f.pc f.slots := by
  obtain ⟨r,path,valid_,_,active,same,origin⟩ := sim.tracks valid entered run
  exact ⟨r,path,valid_,same,by rwa [same,origin] at active⟩

theorem Rules.prefix_ (sim : Rules w p policy oracle) (valid : w.valid start m)
    (entered : w.holds start root (entrySlots root args) 0 (entrySlots root args))
    (run : Prefix p policy oracle root args m host f stack mem state) :
    ∃ r, w.later start r ∧ w.valid r mem ∧ ∃ input, w.holds r f.proc input f.pc f.slots := by
  obtain ⟨r, path, backed, input, active, _⟩ := sim.tracks valid entered run
  exact ⟨r, path, backed, input, active⟩

theorem Rules.returned (sim : Rules w p policy oracle) (valid : w.valid start m)
    (entered : w.holds start root (entrySlots root args) 0 (entrySlots root args))
    (run : Execution p policy oracle (Machine.frame root args) [] m host (.returned ok result) mem state) :
    ∃ r, w.later start r ∧ w.valid r mem ∧ (w.holds r).Exit root (entrySlots root args) ok result := by
  have all {f stack m u out n v} (move : Execution p policy oracle f stack m u out n v)
      (valid : State w start root (entrySlots root args) f stack m) :
      Next w start root (entrySlots root args) (.stop out n) := by
    induction move with
    | stop last => exact sim.step valid last
    | next first _ ih => exact ih (sim.step valid first)
  exact all run ⟨_, w.now _, valid, _, entered, rfl, rfl⟩

end World
end Vive.Core.Reference.Provider
