-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Endless
import ViveProofs.Scheduling.Admission.Dynamic.History.Bits

namespace ViveProofs.Scheduling.Admission.Dynamic.Deadline
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving

variable {p : Checked} {cfg : RunOptions} {policy : RunPolicy} {d : Hosted.Driver σ}
open ViveProofs.Concurrency
open Interference (Move Clean leaves supports)
open Confluence (job thread)
open Vive.Compiler.Correspondence.Scheduling (phase turn forms Branch)
variable {s z : World × σ} {bits : Bits}
open Dynamic.History (pack marker)
variable {e : Session σ}

def Returns (e : Session σ) (b : Bits) (ticks : List Nat) := ∃ t w r, e.path b ticks t w r ∧ phase t ≠ .live

structure Limit (e : Session σ) (bits : Bits) (n : Nat) (tail : Bits) : Prop where
  lower : ∀ {ticks}, Returns e bits ticks → n ≤ ticks.length
  reached : ∀ {ticks}, n ≤ ticks.length → ∃ t s, e.path bits ticks t s tail ∧ phase t ≠ .live

theorem of_exact (ok : e.Model) (time : e.Exact bits n tag m rest) : Limit e bits n rest where
  lower := by
    rintro ts ⟨_,_,_,run,stopped⟩
    obtain ⟨_,done⟩ := ok.stopped run stopped
    exact ((time ts _ _ _).mp done).1
  reached := by
    intro ts le
    obtain ⟨_,_,_,go,_⟩ := time.complete le
    exact ⟨_,_,go,by cases tag <;> intro h <;> cases h⟩

private theorem unused (no : asked i t = false) (a b : Bits) : take d p cfg policy i s t a = take d p cfg policy i s t b :=
  select_iff (fun _ loc needed => by simp [asked,loc,needed] at no)

/-- A finite hosted path consumes exactly a prefix of its
    decision stream, regardless of the remaining proposals. -/
theorem reusable (run : Script d p cfg policy t s b ticks u z r) :
    ∃ pre, b = pack pre r ∧ ∀ q, Script d p cfg policy t s (pack pre q) ticks u z q := by
  induction run with
  | nil => exact ⟨[],rfl,fun _ => .nil⟩
  | @cons i s t b u v _ _ _ _ step _ ih =>
    obtain ⟨pre,p,go⟩ := ih
    cases on : asked i t
    · simp only [Bits.next,on,Bool.false_eq_true,↓reduceIte] at p
      refine ⟨pre,p,fun q => .cons ((unused on _ b).trans step) ?_⟩
      simpa [Bits.next,on] using go q
    · refine ⟨b 0 :: pre,History.unfold_pack.mpr ⟨rfl,?_⟩,fun q => ?_⟩
      · simpa [Bits.next,on] using p
      · refine .cons (u := u) (v := v) step ?_
        rw [on]
        exact go q

end ViveProofs.Scheduling.Admission.Dynamic.Deadline
