-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Physical.Edge

namespace ViveProofs.Optimization.WordFacts.Physical
open Vive.Core SSA SSA.WordFacts

open Reference
def copied (site : Site) (slot : Nat) : WordOp → Option Arg
  | .set d w => if slot == d.home then some (site.lowerWord w) else none
  | .move src d => if slot == d.home then some (.reg src.home) else none
  | .scalar d (.copy src) => if slot == d.home then some (.reg (site.lowerBinding .read src)) else none
  | _ => none

private theorem copy {t : Slots} (src : liveAt s j = .ok v) (hit : Has (t.set! i (some v)) i x) : Has s j x := by
  rw [has_iff] at hit
  have bound : i < t.size := by simpa using (Array.getElem?_eq_some_iff.mp hit).1
  have : v = .word x := by simpa [bound] using hit
  simp [Has,readArg,src,this,bind,Except.bind,pure,Except.pure]

private theorem copied_read (eq : copied site slot op = some a) (raw : runOp policy s m (lowers site op) = .ok out)
    (hit : Has out.slots slot x) : readArg s a = .ok x := by
  unfold copied at eq
  split at eq <;> try contradiction
  all_goals split at eq <;> try contradiction
  all_goals
    rename_i same
    rw [beq_iff_eq] at same
    subst slot
    cases eq
    obtain ⟨_,seen,done⟩ := Result.bind_ok raw
  · cases done
    rw [written hit]
    exact seen
  · cases done
    exact copy seen hit
  · obtain ⟨_,prior,eq⟩ := Result.bind_ok seen
    cases eq
    cases done
    exact copy prior hit

def source (plan : CallFrame.Plan) (site : Site) (exit : Exit) (slot : Nat) : Option Arg :=
  if preserves plan site exit slot then some (.reg slot)
  else match site.instruction with
    | .step op .. => copied site slot op
    | _ => none

theorem Transfer.source (tx : Transfer plan site exit s t) (old : source plan site exit slot = some arg)
    (hit : Has t slot x) : readArg s arg = .ok x := by
  unfold Physical.source at old
  split at old
  · cases old
    exact kept (tx.retained slot (by assumption)) hit
  split at old <;> try contradiction
  rename_i op y n here
  have real : relevant op := by unfold copied at old; split at old <;> first | contradiction | rfl
  obtain ⟨_,_,_,raw,_,rfl⟩ := tx.primitive _ _ _ here real
  exact copied_read old raw hit

def rewind (plan : CallFrame.Plan) (site : Site) (exit : Exit) : Arg → Option Arg
  | .reg i => source plan site exit i
  | .lit n => some (.lit n)

theorem Transfer.rewind (tx : Transfer plan site exit s t) (old : rewind plan site exit slot = some arg)
    (hit : readArg t slot = .ok x) : readArg s arg = .ok x := by
  cases slot with
  | lit n => cases old; exact hit
  | reg i => exact tx.source old hit

end ViveProofs.Optimization.WordFacts.Physical
