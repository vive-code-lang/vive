-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Passage

/-! A counted sequence of ordinary scalar transitions runs under
    any resolver and caller stack, including refusal and return. -/
namespace ViveProofs.Renderer.Views
open Vive C.Views
open Program (Passage)
variable {w : Worker} {s : Slots} {m : Heap}

abbrev scalarRow (b : Block) := b matches .jump _ | .branch .. | .assign .. | .byte .. | .ret _

inductive ScalarTrace (w : Worker) : Nat → Frame → Status → Prop where
  | done : ScalarTrace w 0 f (.running f)
  | more (hit : w.fetch f.label = some b) (quiet : scalarRow b) (ran : step w f = .running next)
      (rest : ScalarTrace w n next r) : ScalarTrace w (n+1) f r
  | finish (hit : w.fetch f.label = some b) (quiet : scalarRow b) (ran : step w f = r)
      (terminal : ∀ k, r ≠ .running k) : ScalarTrace w 1 f r

theorem ScalarTrace.then_ (t : ScalarTrace w j x (.running y)) (u : ScalarTrace w k y r) : ScalarTrace w (k+j) x r := by
  generalize eq : Status.running y = result at t
  induction t with
  | done => cases eq; exact u
  | more hit kind ran tail ih => exact .more hit kind ran (ih eq)
  | finish hit kind ran bad => exact (bad _ eq.symm).elim

private theorem ordinary (hit : w.fetch f.label = some b) (kind : scalarRow b) :
    Program.ClosedAt find w f.label ∧ Program.advance find w f ks = Program.update w ks (step w f) := by
  constructor
  · intro site bad
    rw [bad] at hit
    cases Option.some.inj hit
    contradiction
  · simp only [Program.advance,Program.ordinary,hit]
    cases b <;> first | contradiction | cases step w f <;> rfl

theorem ScalarTrace.pass (h : ScalarTrace w n f r) : Passage find Packed.portable n (.go w f ks) (Program.update w ks r) := by
  induction h with
  | done => exact .done
  | more hit simple_ ran tail ih =>
    obtain ⟨closed,go⟩ := ordinary (find:=find) (ks:=ks) hit simple_
    exact .step closed (by rw [go,ran]; exact ih)
  | finish hit simple_ ran _ =>
    obtain ⟨closed,go⟩ := ordinary (find:=find) (ks:=ks) hit simple_
    exact .step closed (by rw [go,ran]; exact .done)

theorem ScalarTrace.run (h : ScalarTrace w n f r) : C.Views.run w n f = r := by
  induction h with
  | done => rfl
  | more _ _ ran _ ih => simpa only [C.Views.run,ran] using ih
  | finish _ _ ran _ => rw [C.Views.run,ran]; split <;> rfl

theorem ScalarTrace.one (found : w.fetch l = some b) (ok : scalarRow b) (go : b.eval w.vars s m = some (.running f)) :
    ScalarTrace w 1 ⟨l,s,m⟩ (.running f) :=
  .more found ok (by simp [step,found,go]) .done

end ViveProofs.Renderer.Views
