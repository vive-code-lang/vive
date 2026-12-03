-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Sort.Kernel

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Unstable.Candidate

def args (w : Window) (xs : Storage) (choice : Option UInt64) :=
  w.childArgs xs ++ #[reg w.n,choice.map Value.word]

def result (w : Window) (xs : Storage) (m : Memory) : Post := fun ok out t =>
  ∃ choice, ok = choice.isSome ∧ out = args w xs choice ∧ t = m ∧
    match choice with
    | none => w.mayRefuse
    | some seen => seen = 0 ∨ seen = 1

private def entry (w : Window) (xs : Storage) (s : Bank) := ((w.child xs s).set 4 (reg w.n)).set 5 none

private def state (w : Window) (xs : Storage) (last prior pos : Nat) (seen : UInt64) (s : Bank) :=
  let b := ((entry w xs s).set 6 (reg last)).set 7 (reg (last/8))
  ((((b.set 8 (reg prior)).set 9 (reg pos)).put 10 seen).set 11 none)

private abbrev PC (g : Layout p q) (pol : RunPolicy) := At p pol g.candidate.proc 14

variable {w : Window} (g : Layout p q) (accepts : g.engine.Accepts w) (live : w.Valid xs)
  (limit : last < w.n)

private def distance (last pos : Nat) := min (last-pos) (last/8)

include limit in
private theorem advance (inside : pos ≤ last) (r : UInt64) (choice : seen = 0 ∨ seen = 1) (b : Bank)
    (next : pos < last → ∀ s, PC g pol 7 m (state w xs last pos (pos+distance last pos) seen s) (result w xs m)) :
    PC g pol 10 m ((state w xs last prior pos seen b).put 11 r) (result w xs m) := by
  let body := g.candidate_
  have size := w.sized
  refine At.drop (body.site 10) r rfl rfl ?_
  refine testEq (body.site 11) (i := pos) (j := last) rfl rfl (by omega) (by omega) ?_ ?_
  · intro _
    refine At.write (body.site 17) 5 seen rfl ?_
    exact At.finish (body.site 18) (args w xs (some seen)) rfl ⟨some seen,rfl,rfl,rfl,choice⟩
  · intro ne
    refine At.write (body.site 12) 8 pos.toUInt64 rfl ?_
    refine At.compute (body.site 13) 12 (Library.word_sub inside) rfl ?_
    refine selectMin (body.site 14) (left := last-pos) (right := last/8) (by omega) (by omega) rfl rfl ?_
    refine At.compute (body.site 15) 9 (add pos (distance last pos)) rfl (At.jump (body.site 16) ?_)
    exact At.rebase (next (by omega)) rfl

include accepts live limit in
private theorem sample (hasStride : 8 ≤ last) {prior pos : Nat} (order : prior ≤ pos) (inside : pos ≤ last)
    (seen : UInt64) (choice : seen = 0 ∨ seen = 1) (b : Bank) :
    PC g pol 7 m (state w xs last prior pos seen b) (result w xs m) := by
  let body := g.candidate_
  refine accepts.compare (body.site 7) live (i := prior) (j := pos) (by omega) (by omega) rfl (fun _ => rfl) ?_ ?_
  · intro r _
    refine At.zero (body.site 8) r rfl ?_ ?_
    · intro _
      refine At.write (body.site 19) 5 0 rfl ?_
      exact At.finish (body.site 20) (args w xs (some 0)) rfl ⟨some 0,rfl,rfl,rfl,.inl rfl⟩
    · intro _
      have tick (v : UInt64) (flag : v = 0 ∨ v = 1) : ∀ s,
          PC g pol 10 m ((state w xs last prior pos v s).put 11 r) (result w xs m) := by
        intro s
        refine advance g limit inside r flag s ?_
        intro lt bank
        exact sample hasStride (prior := pos) (pos := pos+distance last pos) (by omega) (by unfold distance; omega) v flag bank
      refine At.selectEq (body.site 9) r 1 seen rfl rfl rfl (fun _ => rfl) ?_ ?_
      · intro _; exact At.rebase (tick 1 (.inr rfl)) rfl
      · intro _; exact At.rebase (tick seen choice) rfl
  · intro deny
    exact At.finish (body.site 21) (args w xs none) rfl ⟨none,rfl,rfl,rfl,deny⟩
termination_by last-pos
decreasing_by unfold distance; omega

include accepts live in
theorem run : Produces p pol (Machine.frame g.candidate.proc (args w xs none)) m (result w xs m) := by
  let body := g.candidate_
  refine beginWorker body (s := entry w xs Bank.empty) (n := 14) ?_
    (by simp only [args,Window.childArgs,Window.args,Array.toList_append]; rfl)
  refine At.write (body.site 0) 13 w.n.toUInt64 rfl ?_
  refine testLE (body.site 1) (i := 32) (j := w.n) (by decide) w.sized rfl rfl ?_ ?_
  · intro large
    let last := w.n-1
    let step := last/8
    have size := w.sized
    refine At.compute (body.site 2) 6 (Library.word_sub (a := w.n) (b := 1) (by omega)) rfl ?_
    refine At.compute (body.site 3) 7 (shifted (j := last) (by omega) 3 (by decide)) rfl ?_
    refine At.write (body.site 4) 8 0 rfl ?_
    refine At.write (body.site 5) 9 step.toUInt64 rfl ?_
    refine At.write (body.site 6) 10 0 rfl ?_
    exact At.rebase (sample g accepts live (prior := 0) (pos := step) (last := last)
      (by omega) (by omega) (Nat.zero_le _) (by omega) 0 (.inl rfl)) rfl
  · intro _
    refine At.write (body.site 19) 5 0 rfl ?_
    exact At.finish (body.site 20) (args w xs (some 0)) rfl ⟨some 0,rfl,rfl,rfl,.inl rfl⟩

end Unstable.Candidate

end ViveProofs.Libraries.Resident
