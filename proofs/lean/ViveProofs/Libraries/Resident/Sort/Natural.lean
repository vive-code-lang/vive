-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Sort.By

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Unstable

open Natural (defaultPolicy dropPolicy window)

def naturalBody (byOrder : String) : List Instr :=
  [.step (.pack 3 []) 1 1,
   .step (.borrow 4 3 ⟨false,[]⟩) 2 2,
   .step (.call byOrder [] [0, 1, 2, 4] []) 7 9,
   .step (.drop 3) 4 4,
   .ret true,
   .step (.drop 3) 6 6,
   .ret false,
   .step (.endLoans [4]) 8 8,
   .jump 3,
   .step (.endLoans [4]) 10 10,
   .jump 5]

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

private theorem wrap {w : Window} (g : Default rs p q ty) (pol_ : w.policy = defaultPolicy)
    (ran : Returns p pol fuel (Machine.frame g.worker.proc (w.childArgs w.initial)) m ok (w.childArgs ys) m) :
    ∃ n, Returns p pol n (Machine.frame q (w.args w.initial)) m ok (w.args ys) m := by
  let b := w.bank w.initial Bank.empty
  let packedPolicy := b.set 3 (some defaultPolicy)
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (s := b) (n := 5) ?_ rfl
  refine At.advance (g.body.site 0) (ok := true) (after := m) (t := packedPolicy) rfl ?_
  refine At.advance (g.body.site 1) (ok := true) (after := m) (t := packedPolicy.set 4 w.policyRef) ?_ ?_
  · unfold Window.policyRef
    rw [pol_]
    rfl
  refine At.call g.worker (g.body.site 2) (·.set 0 (w.root ys)) ran rfl (by exact Nat.le_refl 4)
    (restore_set (by simp) rfl) ?_
  cases ok with
  | false =>
    refine At.clear (g.body.site 9) 4 rfl (At.jump (g.body.site 10) ?_)
    refine dropPolicy (g.body.site 5) rfl ?_
    exact At.finish (g.body.site 6) (w.args ys) rfl ⟨rfl,rfl,rfl⟩
  | true =>
    refine At.clear (g.body.site 7) 4 rfl (At.jump (g.body.site 8) ?_)
    refine dropPolicy (g.body.site 3) rfl ?_
    exact At.finish (g.body.site 4) (w.args ys) rfl ⟨rfl,rfl,rfl⟩

theorem Default.run (g : Default rs p q ty) (cap : Nat) (first count : UInt64)
    (inside : first.toNat + count.toNat ≤ xs.size) (addressable : first.toNat + count.toNat ≤ UInt64.size)
    (valid : ∀ i, i < count.toNat → g.plan.Ready (contents xs (i+first.toNat))) :
    let w := window g.plan xs cap first count inside addressable
    ∃ fuel ys, Returns p pol fuel (Machine.frame q (w.args xs)) m true (w.args ys) m ∧
      Result w xs ys 0 w.n true := by
  let w := window g.plan xs cap first count inside addressable
  have policy : g.selection.engine.Accepts w := g.calls.policy rfl rfl
  obtain ⟨_,ok,ys,ran,post_⟩ := byOrder (pol := pol) (m := m) g.selection policy (w.valid valid)
  obtain ⟨fuel,returns_⟩ := wrap g rfl ran
  cases ok with
  | false => exact False.elim (post_.may rfl)
  | true => exact ⟨fuel,ys,returns_,post_⟩

end Unstable

end ViveProofs.Libraries.Resident
