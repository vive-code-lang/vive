-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Clock
import ViveProofs.Renderer.Ordered.Count
import ViveProofs.Renderer.Motion.Rebase
import ViveProofs.Renderer.Peeling.Writes

/-! The index in the user-visible cell follows the modular
    recurrence proved by its trip-count certificate. Before the
    increment it belongs to the current lap. After it the cell
    already holds the next lap's value. -/
namespace ViveProofs.Renderer.Ordered
open Vive.C.Scalar Vive.C.Scalar.Ordered
open Renderer.Motion (cell get Same)
open Renderer.Words (number)
variable {a : Address} {s t : Store} {c : Clock} {m : Mark} {seed bound n : UInt64} {k : Nat} {p : Phase}

def value (c : Clock) (seed : UInt64) (k : Nat) := seed + k.toUInt64 * c.stride

def at_ (phase : Phase) (k : Nat) := if phase = .advanced then k+1 else k

structure Pace (c : Clock) (phase : Phase) (a : Address) (s : Store) (seed bound n : UInt64) (k : Nat) : Prop where
  count : (ascent c.cmp c.stride).count? seed.toNat bound.toNat = some n.toNat
  end_ : k ≤ n.toNat
  inside : phase ≠ .test → k < n.toNat
  lap : s (a c.lap) = some (cell k.toUInt64)
  laps : s (a c.laps) = some (cell n)
  index : s (a c.index) = some (cell (value c seed (at_ phase k)))
  limit : c.limit.eval (get a s) = some (number bound)

def Timed (time : Option Mark) (a : Address) (s : Store) :=
  match time with
  | none => True
  | some m => ∃ x y n k, Pace m.clock m.phase a s x y n k

theorem Pace.keep (pace : Pace c p a s seed bound n k) (same : Same a s t c.cells) : Pace c p a t seed bound n k := by
  obtain ⟨index,tail⟩ := List.forall_mem_cons.mp same
  obtain ⟨lap,tail⟩ := List.forall_mem_cons.mp tail
  obtain ⟨laps,limit⟩ := List.forall_mem_cons.mp tail
  exact ⟨pace.count,pace.end_,pace.inside,lap.trans pace.lap,laps.trans pace.laps,index.trans pace.index,
    (Motion.expression limit).trans pace.limit⟩

theorem steady (held : Timed (some m) a s) (same : Same a s t m.clock.cells) : Timed (some m) a t := by
  obtain ⟨x,y,n,k,pace⟩ := held
  exact ⟨x,y,n,k,pace.keep same⟩

theorem succ_value : value c seed (k+1) = value c seed k + c.stride := by
  change seed + UInt64.ofNat (k+1) * c.stride = _
  rw [UInt64.ofNat_add,UInt64.add_mul,show UInt64.ofNat 1 = 1 from rfl,UInt64.one_mul,←UInt64.add_assoc]
  rfl

private theorem single {b : Fragment} (code : update? (.transfer b) = some op) :
    b = ⟨[],[op],b.next⟩ := by
  unfold update? at code
  split at code <;> try contradiction
  rename_i name eq
  cases code
  cases Block.transfer.inj eq
  rfl

theorem Pace.bump (prev : Pace c .body a s seed bound n k) (same : Same a s t c.reads)
    (index : t (a c.index) = some (cell (value c seed k + c.stride))) :
    Pace c .advanced a t seed bound n k := by
  obtain ⟨lap,tail⟩ := List.forall_mem_cons.mp same
  obtain ⟨laps,limit⟩ := List.forall_mem_cons.mp tail
  refine ⟨prev.count,prev.end_,fun _ => prev.inside (by decide),lap.trans prev.lap,laps.trans prev.laps,?_,
    (Motion.expression limit).trans prev.limit⟩
  simpa [at_,succ_value] using index

theorem transfer {b : Fragment} (keep : Keeps a (.transfer b) prev next) (live : Timed prev a s)
    (ran : b.exec a s = some out) : Timed next a out.store := by
  cases next with
  | none => exact True.intro
  | some mark =>
    obtain ⟨c,p⟩ := mark
    rcases keep with ⟨rfl,stable⟩ | ⟨rfl,rfl,write,stable⟩
    · exact steady live (fun _ hp => Peeling.preserved (stable _ hp) ran)
    obtain ⟨x,y,n,k,pace⟩ := live
    have same := fun i hi => Peeling.preserved (stable i hi) ran
    refine ⟨x,y,n,k,pace.bump same ?_⟩
    have inc := single write
    have val : s (a c.index) = some (cell (value c x k)) := pace.index
    rw [inc,Motion.bump_effect val] at ran
    cases Option.some.inj ran
    simp [put]

theorem resume (keep : Keeps a (.call site) prev next) (live : Timed prev a s) :
    Timed next a (site.restore a s child) := by
  cases next with
  | none => exact True.intro
  | some m =>
    rcases keep with ⟨rfl,stable⟩ | ⟨_,_,invalid,_⟩
    · apply steady live
      intro i hi
      have notBorrowed : site.referent a (a i) = none := stable i hi
      simp [Invocation.restore,notBorrowed]
    · cases invalid

end ViveProofs.Renderer.Ordered
