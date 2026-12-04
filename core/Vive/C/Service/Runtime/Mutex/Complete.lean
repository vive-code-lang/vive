-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Mutex.History

/-!
# Progress within a critical section

A holder reaches a wait, release or process exit after a bounded
number of its own turns. Arbitrary contention is permitted between
these turns. Every atomic invocation has a concrete sequence of
parser-level steps that realizes it.
-/
namespace Vive.C.Service.Runtime.Mutex

private theorem finish (c : Call) (a : Cursor) (room : a.size c.code ≤ bound) :
    let event := Event.mk c (a.value c.code)
    ∃ n, n ≤ bound+1 ∧ Trace files mode mon (List.replicate n c.lane) (.held c a) [event] (release mon event) := by
  induction bound generalizing a with
  | zero =>
    cases step : a.next c.code with
    | more b => have := Cursor.smaller step; omega
    | finish out =>
      have eq := Cursor.advance c.code a
      simp only [step,Next.value] at eq
      dsimp only
      rw [←eq]
      exact ⟨1,by omega,.cons (.release step) .nil⟩
  | succ k ih =>
    cases step : a.next c.code with
    | more b =>
      have smaller := Cursor.smaller step
      obtain ⟨n,le,more⟩ := ih b (by omega)
      have eq := Cursor.advance c.code a
      simp only [step,Next.value] at eq
      dsimp only
      rw [←eq]
      exact ⟨n+1,by omega,.cons (.work step) more⟩
    | finish out =>
      have eq := Cursor.advance c.code a
      simp only [step,Next.value] at eq
      dsimp only
      rw [←eq]
      exact ⟨1,by omega,.cons (.release step) .nil⟩

theorem realizes (valid : Event.valid e files mode mon) :
    ∃ n, n ≤ height e.call.code.body + 3 ∧
      Trace files mode mon (List.replicate n e.call.lane) (.vacant (e.before mon)) [e] (release mon e) := by
  rcases e with ⟨c,ans⟩
  obtain ⟨parsed,run⟩ := valid
  simp only [invoke,parsed.1,Option.map] at run
  cases Option.some.inj run
  let k := Cursor.mk c.input none
  obtain ⟨n,le,trace⟩ := finish (files := files) (mode := mode) (mon := mon) c k (Nat.le_refl _)
  change n ≤ height c.code.body + 2 at le
  exact ⟨n+1,by simpa using Nat.succ_le_succ le,.cons (.acquire parsed rfl) trace⟩

private theorem remaining (tr : Trace files mode mon lanes s es t) (starting : s = .held c a) (empty : es = []) :
    ∃ b, t = .held c b ∧ lanes.count c.lane + b.size c.code ≤ a.size c.code := by
  induction tr generalizing a with
  | nil => exact ⟨a,starting,by simp⟩
  | cons step tail ih =>
    cases starting
    cases step with
    | release done => contradiction
    | work move =>
      have smaller := Cursor.smaller move
      obtain ⟨b,eq,le⟩ := ih rfl empty
      refine ⟨b,eq,?_⟩
      simp [List.count_cons]
      omega
    | contend peer =>
      obtain ⟨b,eq,le⟩ := ih rfl empty
      exact ⟨b,eq,by simpa [List.count_cons,peer] using le⟩

theorem Trace.released (trace : Trace files mode mon lanes (.held c a) es t)
    (enough : a.size c.code < lanes.count c.lane) : es ≠ [] := by
  intro empty
  obtain ⟨_,_,bad⟩ := remaining trace rfl empty
  omega

end Vive.C.Service.Runtime.Mutex
