-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.KeySort.Planning.Code

namespace ViveProofs.Libraries.Resident.KeySort

open Vive.Core Reference Library IndexedSort

namespace Planning

open Stable (Indices Run)
open Stable.Scratch

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {v : Rows}
  (g : Layout p q v.plan)

include g

private theorem empty (none_ : v.n = 0) (s : Bank) :
    PC p pol q 1 m (base v none none s) (result v pol m) := by
  let out := fresh m 0
  have good : Reservation pol m v.n (some out) (identity m) := by rw [none_]; exact .zero rfl (.refl _)
  have run_ : Run v.positions out.map 0 v.n := by rw [none_]; exact .empty
  have length_ : readArg (packed 11 (base v none none s)) (.reg 3) = .ok 0 := by
    change Except.ok v.n.toUInt64 = .ok 0
    rw [none_]; rfl
  refine zero (g.body.site 1) length_ ?_
  refine At.lt (g.body.site 2) (show 1 < UInt64.size by decide) v.limit rfl rfl (by omega) ?_
  intro _
  exact done (idx := some out) (g.body.site 32) rfl (.yes good run_)

private theorem second (many : 1 < v.n) (first : permits pol m v.n) (s : Bank) :
    PC p pol q 6 (grant m v.n) (base v (fresh m v.n) none s) (result v pol m) := by
  let a := fresh m v.n
  let b := fresh (grant m v.n) v.n
  have pos : 0 < v.n := by omega
  refine allocate (g.body.site 6) rfl pos v.limit ?_ ?_
  · intro next
    let work : Stable.IndexPlan.Planner (Merge.reader v) p pol q (acquired m v.n) a b (result v pol m) := {
      length_a := by simp [Merge.reader,a], length_b := by simp [Merge.reader,b]
      target := g.merge, body := g.body, cmp := g.work.cmp, merge := g.work.body
      reads := Merge.reads g.work
      done := by
        intro src dst both sorted frame
        refine Stable.Scratch.drop (g.body.site 31) dst rfl ?_
        exact done (idx := some src) (g.body.site 32) rfl (.yes (.ready many first next both) sorted)
      refused := fun _ h => h.elim }
    exact At.rebase (Stable.IndexPlan.plan work pos) rfl
  · intro declined
    refine Stable.Scratch.drop (g.body.site 4) (fresh m v.n) rfl ?_
    rw [retire_one]
    exact done (idx := none) (g.body.site 5) rfl (.no (.second many first declined))

private theorem create (s : Bank) : PC p pol q 1 m (base v none none s) (result v pol m) := by
  by_cases nil_ : v.n = 0
  · exact empty g nil_ s
  have pos : 0 < v.n := by omega
  refine allocate (g.body.site 1) rfl pos v.limit ?_ ?_
  · intro grant_
    refine At.lt (g.body.site 2) (show 1 < UInt64.size by decide) v.limit rfl rfl ?_ ?_
    · intro many
      exact At.jump (g.body.site 3) (At.rebase (second g many grant_) rfl)
    · intro single
      have len : v.n = 1 := by omega
      have sorted : Run v.positions (fresh m v.n).map 0 v.n := by
        rw [len]
        exact Run.singleton rfl
      exact done (idx := some (fresh m v.n)) (g.body.site 32) rfl (.yes (.single len grant_ (.refl _)) sorted)
  · intro denied
    exact done (idx := none) (g.body.site 5) rfl (.no (.declined pos denied))

/-- The index plan preserves the complete vector. Its keys order
    the output positions stably, and only allocation may refuse. -/
theorem worker : ∃ fuel out after, Returns p pol fuel (Machine.frame q (args v none)) m out.isSome (args v out) after ∧
    Answer v pol m out after := by
  have proof : Produces p pol (Machine.frame q (args v none)) m (result v pol m) := by
    refine Produces.start g.body (n := 11) (s := Bank.empty.set 0 v.slot) ?_ rfl
    refine At.write (g.body.site 0) 3 v.n.toUInt64 rfl ?_
    exact At.rebase (create g) rfl
  obtain ⟨fuel,_,_,after,ran,out,rfl,rfl,post⟩ := proof
  exact ⟨fuel,out,after,ran,post⟩

end Planning

end ViveProofs.Libraries.Resident.KeySort
