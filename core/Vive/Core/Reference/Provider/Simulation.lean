-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.World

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

private def constant (h : Invariant) : World Unit :=
  ⟨fun _ _ => True, fun _ => True.intro, fun _ _ => True.intro, fun _ _ => True, fun _ => h⟩

private theorem rules (sim : Simulation p policy supply holds) (given : Supplies p oracle supply) :
    (constant holds).Rules p policy oracle where
  jump h site := sim.jump h site
  op h site _ ran := ⟨(), True.intro, True.intro, sim.op h site ran⟩
  preflight h site prep := sim.preflight h site prep
  call h site prep found ordinary _ := by
    obtain ⟨child, save⟩ := sim.call h site prep found ordinary
    exact ⟨child, fun _ _ => save⟩
  foreign h site prep found native _ observed :=
    ⟨(), True.intro, True.intro, sim.foreign h site prep (resolved found) native (given _ _ _ found native _ _ _ _ _ observed)⟩

theorem prefix_ (sim : Simulation p policy supply holds) (given : Supplies p oracle supply)
    (entered : holds root (entrySlots root args) 0 (entrySlots root args))
    (run : Prefix p policy oracle root args m host f stack mem state) :
    ∃ input, holds f.proc input f.pc f.slots := by
  obtain ⟨_, _, _, active⟩ := (sim.rules given).prefix_ (start := ()) True.intro entered run
  exact active

theorem atRoot (sim : Simulation p policy supply holds) (given : Supplies p oracle supply)
    (entered : holds root (entrySlots root args) 0 (entrySlots root args))
    (run : Prefix p policy oracle root args m host f [] mem state) :
    f.proc = root ∧ holds root (entrySlots root args) f.pc f.slots := by
  obtain ⟨_, _, _, active⟩ := (sim.rules given).atRoot (start := ()) True.intro entered run
  exact active

theorem returned (sim : Simulation p policy supply holds) (given : Supplies p oracle supply)
    (entered : holds root (entrySlots root args) 0 (entrySlots root args))
    (run : Execution p policy oracle (Machine.frame root args) [] m host (.returned ok result) mem state) :
    holds.Exit root (entrySlots root args) ok result := by
  obtain ⟨_, _, _, ret⟩ := (sim.rules given).returned (start := ()) True.intro entered run
  exact ret

end Simulation
end Vive.Core.Reference.Provider
