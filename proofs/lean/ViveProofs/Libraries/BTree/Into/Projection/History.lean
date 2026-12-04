-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Projection.SetNext

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

namespace Projection

/-- Set iteration extracts the key and leaves a scalar unit.
    Map projections dispose the other field explicitly. -/
inductive Mode where | set | keys | values deriving DecidableEq

def Mode.values_ : Mode → Bool | .values => true | _ => false
def Mode.dispose (mode : Mode) (v : Arena) (m : Memory) (i : Nat) :=
  if mode = .set then m else release (part (!mode.values_) v i) m

def Mode.mem (mode : Mode) (v : Arena) (x : Interval) (b : Bool) (m : Memory) :=
  if x.live then mode.dispose v m (x.rank b) else m

def Impl (mode : Mode) (p : Checked) (b : Bool) (q : CheckedProc) : Type :=
  match mode with
  | .set => SetNext.Layout p q b
  | .keys => Next.Layout p q false b
  | .values => Next.Layout p q true b

theorem worker (mode : Mode) (g : Impl mode p b q) (fit : Fits v z) (ok : Consuming v s x) :
    ∃ fuel out, Returns p pol fuel (Machine.frame q (Next.args v x s none)) m (decide x.live)
      (Next.args v (x.next b) out (field mode.values_ v x b)) (mode.mem v x b m) ∧
        Consuming v out (x.next b) ∧ Step.Effect v x s b out := by
  cases mode with
  | set => simpa [Mode.values_,Mode.mem,Mode.dispose] using SetNext.worker (pol:=pol) (m:=m) g fit ok
  | keys => exact Next.worker g fit ok
  | values => exact Next.worker g fit ok

def settle (mode : Mode) (v : Arena) (x : Interval) (ds : List Bool) (m : Memory) :=
  (x.selected ds).foldl (mode.dispose v) m

theorem settle_step (mode : Mode) (v : Arena) (x : Interval) (d : Bool) (ds : List Bool) (m : Memory) :
    settle mode v x (d::ds) m = settle mode v (x.next d) ds (mode.mem v x d m) := by
  by_cases h : x.live <;> simp [settle,Interval.selected,Interval.pick,Mode.mem,h]

inductive History (mode : Mode) (v : Arena) (p : Checked) (pol : RunPolicy) (q : Bool → CheckedProc) :
    Interval → Cursor → Memory → List Bool → Cursor → Memory → Prop where
  | nil : History mode v p pol q x s m [] s m
  | step (ran : Returns p pol cost (Machine.frame (q d) (Next.args v x s none)) m (decide x.live)
        (Next.args v (x.next d) t (field mode.values_ v x d)) (mode.mem v x d m)) (side : Step.Effect v x s d t)
      (next_ : History mode v p pol q (x.next d) t (mode.mem v x d m) ds out mem) :
      History mode v p pol q x s m (d::ds) out mem

theorem history (mode : Mode) (q : Bool → CheckedProc) (g : ∀ b, Impl mode p b (q b)) (fit : Fits v z)
    (ok : Consuming v s x) (ds : List Bool) :
    ∃ out, History mode v p pol q x s m ds out (settle mode v x ds m) ∧ Consuming v out (x.consume ds) := by
  induction ds generalizing x s m with
  | nil => exact ⟨s,.nil,ok⟩
  | cons d ds ih =>
    obtain ⟨_,t,ran,ready,effect⟩ := worker (pol:=pol) (m:=m) mode (g d) fit ok
    obtain ⟨out,trail,valid⟩ := ih (m:=mode.mem v x d m) ready
    rw [settle_step]
    exact ⟨out,.step ran effect trail,valid⟩

end Projection

end Into

end ViveProofs.Libraries.BTree
