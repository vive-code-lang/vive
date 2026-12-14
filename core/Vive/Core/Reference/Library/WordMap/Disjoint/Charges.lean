-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Disjoint.Acquire

/-! Scratch is always gone on return. A successful split retains
    exactly two query-sized stores until restoration. -/
namespace Vive.Core.Reference.Library.WordMap.Disjoint.Request
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K] (x : Request K)

private theorem charge (m : Memory) :
    (x.reserve m).2.held=m.held+(if (x.reserve m).1 then x.r.n else 0) := by
  unfold reserve Reference.request
  split <;> rename_i h
  · simp [beq_iff_eq.mp h]
  · dsimp only;split <;> simp_all

theorem retained : x.result.final.held=x.mem.held+(if x.result.ok then 2*x.r.n else 0) := by
  have a : x.first.2.held=x.mem.held+(if x.first.1 then x.r.n else 0):=x.charge x.mem
  have b : x.second.2.held=x.first.2.held+(if x.second.1 then x.r.n else 0):=x.charge x.plan.mem
  have c : x.third.2.held=x.second.2.held+(if x.third.1 then x.r.n else 0):=x.charge x.second.2
  change (x.memory x.outcome).held=x.mem.held+(if x.outcome==.accepted then 2*x.r.n else 0)
  unfold outcome
  by_cases f : x.first.1
  · by_cases ok : x.stop=x.r.n
    · by_cases s : x.second.1
      · by_cases t : x.third.1 <;> simp [f,ok,s,t,memory,free,undo,a,b,c] <;>omega
      · simp [f,ok,s,memory,free,undo,a,b]
    · simp [f,ok,memory,free,undo,plan,a]
  · simp [f,memory,a]

theorem roundtrip (ok : x.result.ok) :
    x.batch.Valid ∧ x.batch.aligned ∧
    (x.batch.refill 0 x.batch.keys.size).mapOwner=x.r.map ∧
    (x.batch.released x.result.final).held=x.mem.held := by
  have ready := x.opened (beq_iff_eq.mp ok)
  refine ⟨x.r.usable ready (Nat.le_refl _),x.r.aligned (Nat.le_refl _),x.r.roundtrip ready (Nat.le_refl _),?_⟩
  have sizes:=x.r.layout x.r.n
  simp only [MapDisjoint.Batch.released,batch,sizes.1,sizes.2.1,x.retained,ok,↓reduceIte];omega

end Vive.Core.Reference.Library.WordMap.Disjoint.Request
