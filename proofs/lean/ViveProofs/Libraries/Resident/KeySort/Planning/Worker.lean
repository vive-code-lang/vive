-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.KeySort.Planning.Fill

namespace ViveProofs.Libraries.Resident.KeySort

open Vive.Core Reference Library IndexedSort

namespace Planning

open Stable (Indices Run Runs)
open Stable.Scratch
open Stable (edge)

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {v : Rows}
  {width k : Nat} (g : Layout p q v.plan) (grants : Grants pol m v.n) (small : width ≤ v.n)

include g

private theorem empty (none_ : v.n = 0) (s : Bank) :
    PC p pol q 1 m (base v none none s) (result v pol m) := by
  let out := fresh m 0
  have good : Reservation pol m v.n (some out) (identity m) := by rw [none_]; exact .zero rfl (.refl _)
  have run_ : Run v.positions out.map 0 v.n := by rw [none_]; exact .empty
  have length_ : readArg (packed 12 (base v none none s)) (.reg 4) = .ok 0 := by
    change Except.ok v.n.toUInt64 = .ok 0
    rw [none_]; rfl
  refine zero (g.body.site 1) length_ ?_
  refine At.write (g.body.site 2) 5 0 rfl ?_
  refine At.lt (g.body.site 3) (show 0 < UInt64.size by decide) v.limit rfl rfl (by omega) ?_
  intro _
  refine At.lt (g.body.site 7) (show 1 < UInt64.size by decide) v.limit rfl rfl (by omega) ?_
  intro _
  exact done (idx := some out) (g.body.site 29) rfl (.yes good run_)

private theorem create (s : Bank) : PC p pol q 1 m (base v none none s) (result v pol m) := by
  by_cases nil_ : v.n = 0
  · exact empty g nil_ s
  have pos : 0 < v.n := by omega
  refine allocate (g.body.site 1) rfl pos v.limit ?_ ?_
  · intro grant_
    refine At.write (g.body.site 2) 5 0 rfl ?_
    exact At.rebase (fill g pos grant_ 0 (Nat.zero_le _) _ (.refl _) (by intro _ h; omega)) rfl
  · intro denied
    exact done (idx := none) (g.body.site 32) rfl (.no (.declined pos denied))

/-- The index plan preserves the complete vector. Its keys order
    the output positions stably, and only allocation may refuse. -/
theorem worker : ∃ fuel out after, Returns p pol fuel (Machine.frame q (args v none)) m out.isSome (args v out) after ∧
    Answer v pol m out after := by
  have proof : Produces p pol (Machine.frame q (args v none)) m (result v pol m) := by
    refine Produces.start g.body (n := 12) (s := Bank.empty.set 0 v.slot) ?_ rfl
    refine At.write (g.body.site 0) 4 v.n.toUInt64 rfl ?_
    exact At.rebase (create g) rfl
  obtain ⟨fuel,_,_,after,ran,out,rfl,rfl,post⟩ := proof
  exact ⟨fuel,out,after,ran,post⟩

end Planning

end ViveProofs.Libraries.Resident.KeySort
