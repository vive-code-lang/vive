-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Test
import ViveProofs.Renderer.Ordered.Clock

/-! The private comparison agrees with the source comparison at
    all reachable laps, including the first failing test. -/
namespace ViveProofs.Renderer.Ordered
open Vive.C.Scalar Vive.C.Scalar.Ordered
open Renderer.Motion (get)
variable {c : Clock} {a : Address} {s : Store} {f : Fragment} {n : UInt64} {k : Nat}

private theorem choose (h : Renderer.Test (get a s) x flag) :
    (jumpIf x yes no).exec a s = some ⟨if flag then yes else no,s⟩ := by
  rw [jumpIf,Fragment.exec_specified,execute_cons,branch_exec h]
  cases flag <;> rfl

private theorem less (h : k ≤ n.toNat) : Vive.Core.IR.Cmp.lt.eval k.toUInt64 n = decide (k < n.toNat) := by
  have bound : k < 2^64 := by have := n.toNat_lt; omega
  simp [Vive.Core.IR.Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat,Nat.mod_eq_of_lt bound]

theorem Pace.lap_test (x : Pace c .test a s init stop n k) :
    (jumpIf c.test yes no).exec a s = some ⟨if k < n.toNat then yes else no,s⟩ := by
  have test := Words.cmp .lt (Motion.load x.lap) (Motion.load x.laps)
  rw [less x.end_] at test
  simpa only [Clock.test,readWord,decide_eq_true_eq] using choose (yes := yes) (no := no) test

theorem Pace.old_test (x : Pace c .test a s init stop n k) :
    (jumpIf c.original yes no).exec a s = some ⟨if k < n.toNat then yes else no,s⟩ := by
  have test := Words.cmp c.cmp (Motion.load x.index) x.limit
  have eq : c.cmp.eval (value c init (at_ .test k)) stop = decide (k < n.toNat) := test_at x.count x.end_
  rw [eq] at test
  simpa only [Clock.original,readWord,decide_eq_true_eq] using choose (yes := yes) (no := no) test

theorem same (mark : Timed time a s) : (restoreTest time f).exec a s = f.exec a s := by
  unfold restoreTest
  split <;> try rfl
  obtain ⟨_,_,_,_,pace⟩ := mark
  split <;> try rfl
  rename_i typed
  conv => rhs; rw [typed]
  exact pace.old_test.trans pace.lap_test.symm

theorem Pace.enter (x : Pace c .test a s init stop n k) (inside : k < n.toNat) : Pace c .body a s init stop n k :=
  ⟨x.count,x.end_,fun _ => inside,x.lap,x.laps,x.index,x.limit⟩

theorem reached (keep : Carries a (.transfer f) out.label prev next) (live : Timed prev a s)
    (ran : f.exec a s = some out) : Timed next a out.store := by
  rcases keep with normal | entered
  · exact transfer normal live ran
  cases next with
  | none => exact True.intro
  | some m =>
    obtain ⟨c,phase⟩ := m
    cases phase <;> try contradiction
    obtain ⟨rfl,code,diff⟩ := entered
    obtain ⟨x,y,n,k,pace⟩ := live
    rw [code,pace.lap_test] at ran
    have store := congrArg Exit.store (Option.some.inj ran)
    change s = out.store at store
    rw [←store]
    by_cases valid : k < n.toNat
    · exact ⟨x,y,n,k,pace.enter valid⟩
    rw [if_neg valid] at ran
    exact (diff (congrArg Exit.label (Option.some.inj ran)).symm).elim

theorem returned (keep : Carries a (.call site) label prev next) (live : Timed prev a s) :
    Timed next a (site.restore a s child) :=
  resume (keep.resolve_right (fun x => x)) live

end ViveProofs.Renderer.Ordered
