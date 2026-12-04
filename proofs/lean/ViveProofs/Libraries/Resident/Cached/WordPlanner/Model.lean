-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Model.Plan
import ViveProofs.Libraries.Resident.Cached.WordPlanner.Merge.Worker
import ViveProofs.Libraries.Resident.Cached.Radix.Worker.Contract

namespace ViveProofs.Libraries.Resident.Cached.WordPlanner

open Vive.Core Reference Library IndexedSort

open KeySort (Rows)
open KeySort.Direction (Matches)
open Stable (Indices Run)
open Stable.NaturalRun (Span)
open Stable.Scratch

/-- The two maximal runs examined after direction detection. A strict
    descending run has no tied keys and may be read in reverse. -/
structure Split (v : Rows) where
  key : Radix.IsWord v
  mixed : Matches v .mixed
  mid : Nat
  cut : Nat
  left : Bool
  right : Bool
  one : Span v.order v.values 0 v.n mid left
  two : Span v.order v.values mid v.n cut right

theorem middle {v : Rows} (dir : Matches v .mixed) (first : Span v.order v.values 0 v.n k b) :
    0 < k ∧ k < v.n := by
  have limit := first.limit
  have ne : k ≠ v.n := by
    intro eq
    subst k
    cases b with
    | false => exact dir.1 first.chain
    | true => exact dir.2 first.chain
  exact ⟨first.active (by omega),by omega⟩

theorem Split.between {v : Rows} (x : Split v) : 0 < x.mid ∧ x.mid < v.n := middle x.mixed x.one

def Split.data {v : Rows} (x : Split v) (done : x.cut = v.n) : Merge.Data :=
  ⟨v,x.key,x.mid,x.between.1,x.between.2,x.left,x.right,x.one.chain,done ▸ x.two.chain⟩

/-- A selected cached plan records the algorithm and its actual storage
    outcome. Two runs need n indices and more runs need 2n+256. -/
inductive Produced (v : Rows) (pol : RunPolicy) (m : Memory) : Option Plan → Memory → Prop where
  | common (ordered : ¬Matches v .mixed) (work : Plan.Calculation v pol m out after) : Produced v pol m out after
  | paired (x : Split v) (done : x.cut = v.n) (work : Merge.Result (x.data done) pol m idx after) :
      Produced v pol m (idx.map Plan.mixed) after
  | radix (x : Split v) (more : x.cut < v.n) (work : Radix.Worker.Result v pol m idx after) :
      Produced v pol m (idx.map Plan.mixed) after

private theorem ready {v : Rows} {t : Indices} (len : v.n ≤ n) (same : (fresh m n).Same t)
    (order : Run v.positions t.map 0 v.n) : Plan.Ready v (Plan.mixed t) :=
  ⟨order,fun _ => by change v.n ≤ t.size; rw [same.size,size_fresh]; exact len⟩

theorem Produced.sorted (h : Produced v pol m out after) : ∀ p, out = some p → Plan.Ready v p := by
  cases h with
  | common _ home => exact home.sorted
  | paired x done work =>
    cases work with
    | no => intro _ impossible; cases impossible
    | yes _ same order =>
      rintro _ ⟨⟩
      exact ready (Nat.le_refl v.n) same order
  | radix x more work =>
    cases work with
    | oversize | unavailable => intro _ impossible; cases impossible
    | plan _ _ same order =>
      rintro _ ⟨⟩
      exact ready (show v.n ≤ Radix.space v.n by unfold Radix.space; omega) same order

theorem Produced.storage (h : Produced v pol m out after) :
    after.held = m.held + ((out.map (·.indices.size)).getD 0) := by
  cases h with
  | common _ home => exact home.storage
  | paired x done work =>
    cases work with
    | no => rfl
    | yes _ same _ => simp [Plan.mixed,grant,same.size]
  | radix x more work =>
    cases work with
    | oversize | unavailable => rfl
    | plan _ _ same _ => simp [Plan.mixed,grant,same.size]

end ViveProofs.Libraries.Resident.Cached.WordPlanner
