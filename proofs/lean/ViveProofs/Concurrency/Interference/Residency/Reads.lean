-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Reads

namespace ViveProofs.Concurrency.Interference.Residency
open Vive.Core Reference

open Interleaving

/-- Compare with a store in which all existing byte arrays are
    resident. Their addresses, contents and extents are identical. -/
def fill (m : Memory) := {m with vacantRegions := {}}
def world (w : Scheduler.World) := {w with memory := fill w.memory}
def result (e : Effect) := {e with mem := fill e.mem}

theorem present (h : ByteRegion.valid m.regions r) : valid (fill m) ⟨r,0,0⟩ :=
  ⟨h,Nat.zero_le _,by cases r <;> simp [fill,ByteRegion.stored?]⟩

private theorem bind_map {r : Result α} {f g : α → Result Effect} (h : ∀ x, g x = (f x).map result) :
    (r >>= g) = (r >>= f).map result := by
  cases r with
  | error => rfl
  | ok x => exact h x

private theorem host : hostResult s (fill m) op = hostResult s m op := by cases op <;> rfl

theorem read (reader : readOp op) : runOp policy s (fill m) op = (runOp policy s m op).map result := by
  cases op <;> try contradiction
  case object op =>
    cases op <;> try contradiction
    all_goals
      simp only [runOp,objectOp,fill]
      repeat' first | rfl | (apply bind_map; intro x) | split
  case host op =>
    simp only [runOp,hostOp,host]
    apply bind_map; rintro ⟨_,_⟩; rfl
  all_goals
    simp only [runOp]
    repeat' first | rfl | (apply bind_map; intro x) | split

end ViveProofs.Concurrency.Interference.Residency
