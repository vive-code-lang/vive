-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Natural
import ViveProofs.Libraries.Resident.Stable.Worker.Main
import ViveProofs.Libraries.Resident.Wrapper

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

theorem natural (a : Natural.CheckedOrder p q projection)
    (allowed : w.allowed = projection.Ready) (ordered : w.order = projection.order) : Exact p q w fallible := by
  intro pol m x y hx hy
  rw [allowed] at hx hy
  obtain ⟨n,r,done,answer⟩ := a.exact (policy := w.policy) (pol := pol) (m := m) hx hy
  exact ⟨n,some r,done,by unfold Reply; rw [ordered]; exact answer,by simp⟩

abbrev Structural (projection : StructuralKeys.Plan) (calls : List (Sorting.PolicyCall p)) :=
  ∀ c ∈ calls, Nonempty (Natural.CheckedOrder p c.1.proc projection)

private def structural? (projection : StructuralKeys.Plan) :
    (calls : List (Sorting.PolicyCall p)) → Option (PLift (Structural projection calls))
  | [] => some ⟨by intro c mem; cases mem⟩
  | c::rest => do
    let order ← Natural.inspect p c.1.proc projection
    let tail ← structural? projection rest
    return ⟨by
      intro worker hit
      rcases List.mem_cons.mp hit with eq | h
      · subst worker; exact ⟨order⟩
      · exact tail.down _ h⟩

structure Default (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) where
  worker : Target p
  body : Body q (Natural.naturalBody worker.name) 2
  plan : StructuralKeys.Plan
  declared : StructuralKeys.Declared rs .ordering ty plan
  algorithm : Sorting.Layout p worker.proc
  calls : Structural plan algorithm.calls

def read (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) : Option (Default rs p q ty) := do
  let worker ← target p q 2
  let body ← body? q (Natural.naturalBody worker.name) 2
  let plan ← StructuralKeys.infer rs .ordering p.procs.length ty
  let impl ← Sorting.inspect p worker.proc
  let ok ← structural? plan.val impl.calls
  return ⟨worker,body.down,plan.val,plan.property,impl,ok.down⟩

theorem Default.run (g : Default rs p q ty) (cap : Nat) (first count : UInt64)
    (inside : first.toNat + count.toNat ≤ xs.size) (addressable : first.toNat + count.toNat ≤ UInt64.size)
    (valid : ∀ i, i < count.toNat → g.plan.Ready (contents xs (i+first.toNat))) :
    let w := Natural.window g.plan xs cap first count inside addressable
    ∃ fuel ys after, Returns p pol fuel (Machine.frame q (w.args xs)) m true (w.args ys) after ∧
      Sorting.Outcome w pol m ys true after := by
  let w := Natural.window g.plan xs cap first count inside addressable
  have policy : Sorting.Policies g.algorithm w := by
    intro call hit
    obtain ⟨c⟩ := g.calls call hit
    exact natural c rfl rfl
  obtain ⟨_,ok,ys,after,ran,post⟩ := Sorting.worker (pol := pol) (m := m) g.algorithm (w.valid valid) policy.enough
  obtain ⟨fuel,done⟩ := Natural.wrap g.worker g.body rfl ran
  cases ok with
  | false => exact False.elim (post.refused rfl)
  | true => exact ⟨fuel,ys,after,done,post⟩

end ViveProofs.Libraries.Resident.Stable
