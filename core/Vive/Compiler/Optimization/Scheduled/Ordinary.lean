-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Scheduled.State

/-! Apply the original local rewrite theorem to ordinary operations
on the scheduled pair. The current slots can differ under their mask. -/
namespace Vive.Compiler.Optimization.Scheduled
open Core Reference
open Banks (Context state tick Rows keys)
variable {p q : Checked} {a b : Context} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy}
variable {i pc y n d : Nat} {s t : Slots} {ls rs : Rows} {held : Standard.Local} {w : Scheduler.World}

def changes (a : CheckedProc) (rows : Rows) : Instr → Rows
  | .step op .. => Banks.changes a rows op
  | _ => rows

theorem unchanged : keys (changes a.proc ls ins) = keys ls := by
  cases ins <;> first | rfl | exact Banks.changes_keeps

theorem ordinary_tick (site : a.proc.code[pc]? = some ins) (ord : plain ins) :
    tick p cfg policy i (state a pc s held ls w) =
      (perform ins policy s w.memory).toOption.bind fun e => state a e.pc e.slots held (changes a.proc ls ins) {w with memory := e.mem} := by
  cases ins with
  | ret _ | fault => contradiction
  | jump k => exact Banks.jump_tick site
  | step op y n =>
    rw [Banks.plain_tick site ord]
    simp only [perform]
    cases runOp policy s w.memory op <;> rfl

theorem Here.performed (site : f.code[pc]? = some ins) (h : Here f pc)
    (ran : perform ins policy s mem = .ok out) : Here f out.pc := by
  cases ins with
  | ret _ | fault => cases ran
  | jump k => cases ran; exact h.next site (.head _)
  | step op y n =>
    cases raw : runOp policy s mem op <;> simp only [perform,raw,Except.map] at ran <;> cases ran
    exact h.next site (runOp_successor raw)

theorem ordinary (path : Chain p policy names a b) (live : Live p policy a.proc b.proc pc s t ls rs)
    (site₁ : a.proc.code[pc]? = some ins) (site₂ : b.proc.code[pc]? = some out)
    (ord₁ : plain ins) (ord₂ : plain out) (local_ : Local (positions p a.proc b.proc pc) (positions p a.proc b.proc) (readings p a.proc pc) ins out) :
    Moves p q names cfg policy i a b pc s t held ls rs w := by
  have pair := local_.step (mem := w.memory) (policy := policy) live.past.holds live.agree
  unfold Moves
  rw [ordinary_tick site₁ ord₁,ordinary_tick site₂ ord₂]
  generalize l : perform ins policy s w.memory = x at pair ⊢
  generalize r : perform out policy t w.memory = z at pair ⊢
  cases pair with
  | error => exact .error
  | done slots =>
    have visited := live.here.performed site₂ r
    exact .next path (live.keep (live.past.performed site₁ l) visited slots unchanged unchanged)

theorem choice (path : Chain p policy names a b) (live : Live p policy a.proc b.proc pc s t ls rs)
    (site₁ : a.proc.code[pc]? = some (.step .choice y n)) (site₂ : b.proc.code[pc]? = some (.step .choice y n))
    (cover : Covered (positions p a.proc b.proc pc) (positions p a.proc b.proc) y n) :
    Moves p q names cfg policy i a b pc s t held ls rs w := by
  unfold Moves
  rw [Banks.choice_tick site₁,Banks.choice_tick site₂]
  exact .next path (live.keep (live.past.scheduled site₁ .choice) (live.here.taken site₂ rfl cfg.branch)
    (live.agree.widen (cover.taken cfg.branch)) rfl rfl)

end Vive.Compiler.Optimization.Scheduled
