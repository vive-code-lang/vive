-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Apply.Code

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Apply

inductive Stage where
  | outer (cur last : Option Value)
  | inner (i : Nat) (last : Option Value)

def Stage.frame (q : CheckedProc) (w : Window) (ys : Storage) (id_ : Nat) (xs : Table) (first : Nat)
    (stage : Stage) (bounded := true) : Machine.Frame :=
  match stage with
  | .outer cur last => scan q w ys id_ xs first cur last bounded
  | .inner i last => follow q w ys id_ xs first i last bounded

def Stage.invariant (w : Window) (goal : Sequence Value) (ys : Storage) (xs : Table) (first : Nat) : Stage → Prop
  | .outer .. => Realizes goal w.n (index xs) (w.read ys) ∧ Fixed (index xs) first ∧ first ≤ w.n
  | .inner i _ => Cycle goal w.n first i (index xs) (w.read ys)

/-- Each fixed destination takes six steps. A non-fixed edge also
    pays for a turn or the closing write. Two steps exit the loop. -/
def Stage.cost (n first : Nat) (xs : Table) (stage : Stage) (fee := 11) :=
  let work := match stage with
    | .outer .. => 6*(n-first)
    | .inner .. => 4+6*(n-(first+1))
  2 + work + fee*remaining (index xs) n

structure Outcome (w : Window) (goal : Sequence Value) (ys zs : Storage) (xs ts : Table) : Prop where
  valid : w.Valid zs
  moves : Moves w.n (w.read ys) (w.read zs)
  order : ∀ i, i < w.n → w.read zs i = goal i
  fixed : Fixed (index ts) w.n
  preserved : Preserved w.n xs ts

theorem Outcome.finish {w : Window} (valid : w.Valid ys) (h : Realizes goal w.n (index xs) (w.read ys))
    (done : Fixed (index xs) w.n) : Outcome w goal ys ys xs xs := by
  refine ⟨valid,.same,?_,done,.ok⟩
  intro i low
  simpa [done i low] using h.residents i low

theorem Outcome.step (end_ : Outcome w goal mid zs (normalize xs i) ts)
    (inside : i < w.n) (moved : Moves w.n (w.read ys) (w.read mid)) : Outcome w goal ys zs xs ts :=
  ⟨end_.valid,moved.trans end_.moves,end_.order,end_.fixed,(Preserved.ok.step i inside).trans end_.preserved⟩

def Finished (p : Checked) (pol : RunPolicy) (m : Memory) (fuel : Nat) (f : Machine.Frame) (w : Window)
    (goal : Sequence Value) (ys : Storage) (out : Storage → Table → Slots) (xs : Table) :=
  ∃ zs ts, Returns p pol fuel f m true (out zs ts) m ∧ Outcome w goal ys zs xs ts

abbrev Done (p : Checked) (pol : RunPolicy) (m : Memory) (fuel : Nat) (f : Machine.Frame) (w : Window)
    (goal : Sequence Value) (ys : Storage) (id_ : Nat) (xs : Table) :=
  Finished p pol m fuel f w goal ys (fun zs ts => args w zs id_ ts) xs

theorem Reach.done (start : Reach p pol m f g cost) (covered : n+cost ≤ fuel)
    (h : Finished p pol m n g w goal ys fields xs) : Finished p pol m fuel f w goal ys fields xs := by
  obtain ⟨zs,ts,out,result⟩ := h
  exact ⟨zs,ts,(start out).extend covered,result⟩

theorem Reach.moved (start : Reach p pol m f g cost) (covered : n+cost ≤ fuel)
    (h : Finished p pol m n g w goal mid fields (normalize xs i))
    (inside : i < w.n) (moves : Moves w.n (w.read ys) (w.read mid)) : Finished p pol m fuel f w goal ys fields xs := by
  obtain ⟨zs,ts,out,result⟩ := h
  exact ⟨zs,ts,(start out).extend covered,result.step inside moves⟩

end Apply

end ViveProofs.Libraries.Resident.Stable
