-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Natural
import ViveProofs.Libraries.Resident.Sort.By
import ViveProofs.Libraries.Resident.Wrapper

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Unstable

open Natural (defaultPolicy dropPolicy window)

abbrev naturalBody := Natural.naturalBody

structure Default (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) where
  worker : Target p
  body : Body q (naturalBody worker.name) 2
  plan : StructuralKeys.Plan
  declared : StructuralKeys.Declared rs .ordering ty plan
  selection : Layout p worker.proc
  calls : Natural.CheckedOrder p selection.engine.child.view_.cmp.proc plan

def read [DecidableEq Instr] (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) :
    Option (Default rs p q ty) := do
  let worker ← target p q 2
  let body ← body? q (naturalBody worker.name) 2
  let plan ← StructuralKeys.infer rs .ordering p.procs.length ty
  let selection ← inspect p worker.proc
  let calls ← Natural.inspect p selection.engine.child.view_.cmp.proc plan.val
  return ⟨worker,body.down,plan.val,plan.property,selection,calls⟩

theorem Default.run (g : Default rs p q ty) (cap : Nat) (first count : UInt64)
    (inside : first.toNat + count.toNat ≤ xs.size) (addressable : first.toNat + count.toNat ≤ UInt64.size)
    (valid : ∀ i, i < count.toNat → g.plan.Ready (contents xs (i+first.toNat))) :
    let w := window g.plan xs cap first count inside addressable
    ∃ fuel ys, Returns p pol fuel (Machine.frame q (w.args xs)) m true (w.args ys) m ∧
      Result w xs ys 0 w.n true := by
  let w := window g.plan xs cap first count inside addressable
  have policy : g.selection.engine.Accepts w := g.calls.policy rfl rfl
  obtain ⟨_,ok,ys,ran,post_⟩ := byOrder (pol := pol) (m := m) g.selection policy (w.valid valid)
  obtain ⟨fuel,returns_⟩ := Natural.wrap g.worker g.body rfl ran
  cases ok with
  | false => exact False.elim (post_.may rfl)
  | true => exact ⟨fuel,ys,returns_,post_⟩

end Unstable

end ViveProofs.Libraries.Resident
