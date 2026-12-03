-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Select.By

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Select

abbrev defaultPolicy := Value.record []

def publicArgs (w : Window) (xs : Storage) (k : Nat) := w.args xs ++ #[reg k]

def naturalBody (byOrder : String) : List Instr :=
  [.step (.set 6 (.reg 3)) 1 1,
   .step (.pack 4 []) 2 2,
   .step (.borrow 5 4 ⟨false,[]⟩) 3 3,
   .step (.call byOrder [] [0, 1, 2, 5, 6] []) 8 10,
   .step (.drop 4) 5 5,
   .ret true,
   .step (.drop 4) 7 7,
   .ret false,
   .step (.endLoans [5]) 9 9,
   .jump 4,
   .step (.endLoans [5]) 11 11,
   .jump 6]

structure Default (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) where
  worker : Target p
  body : Body q (naturalBody worker.name) 3
  plan : StructuralKeys.Plan
  declared : StructuralKeys.Declared rs .ordering ty plan
  selection : Layout p worker.proc
  calls : Natural.CheckedOrder p (comparator selection.range).proc plan

def read [DecidableEq Instr] (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) :
    Option (Default rs p q ty) := do
  let worker ← target p q 3
  let body ← body? q (naturalBody worker.name) 3
  let plan ← StructuralKeys.infer rs .ordering p.procs.length ty
  let selection ← inspect p worker.proc
  let calls ← Natural.inspect p (comparator selection.range).proc plan.val
  return ⟨worker,body.down,plan.val,plan.property,selection,calls⟩

private def start (w : Window) (xs : Storage) (k : Nat) := (w.bank xs Bank.empty).set 3 (reg k)

private theorem dropPolicy (site : q.code[pc]? = some (.step (.drop i) y z))
    (read : liveAt (packed n s) i = .ok defaultPolicy)
    (next : At p pol q n y m (Bank.set s i none) P) : At p pol q n pc m s P := by
  refine At.clear site i ?_ next
  simp [runOp,read,release,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]

private theorem wrap (g : Default rs p q ty) (pol_ : w.policy = defaultPolicy)
    (ran : Returns p pol fuel (Machine.frame g.worker.proc (args w w.initial k)) m ok (args w ys k) m) :
    ∃ n, Returns p pol n (Machine.frame q (publicArgs w w.initial k)) m ok (publicArgs w ys k) m := by
  let b := start w w.initial k
  let packedPolicy := ((b.set 6 (reg k)).set 4 (some defaultPolicy))
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (s := b) (n := 7) ?_ rfl
  refine At.write (g.body.site 0) 6 k.toUInt64 rfl ?_
  refine At.advance (g.body.site 1) (ok := true) (after := m) (t := packedPolicy) rfl ?_
  refine At.advance (g.body.site 2) (ok := true) (after := m) (t := packedPolicy.set 5 w.policyRef) ?_ ?_
  · unfold Window.policyRef
    rw [pol_]
    rfl
  refine At.call g.worker (g.body.site 3) (·.set 0 (w.root ys)) ran rfl (by exact Nat.le_refl 5)
    (restore_set (by simp) rfl) ?_
  cases ok with
  | false =>
    refine At.clear (g.body.site 10) 5 rfl (At.jump (g.body.site 11) ?_)
    refine dropPolicy (g.body.site 6) rfl ?_
    exact At.finish (g.body.site 7) (publicArgs w ys k) rfl ⟨rfl,rfl,rfl⟩
  | true =>
    refine At.clear (g.body.site 8) 5 rfl (At.jump (g.body.site 9) ?_)
    refine dropPolicy (g.body.site 4) rfl ?_
    exact At.finish (g.body.site 5) (publicArgs w ys k) rfl ⟨rfl,rfl,rfl⟩

def window (plan : StructuralKeys.Plan) (xs : Storage) (cap : Nat) (first count : UInt64)
    (inside : first.toNat + count.toNat ≤ xs.size) (addressable : first.toNat + count.toNat ≤ UInt64.size) : Window :=
  ⟨xs,cap,first,count,defaultPolicy,inside,addressable,plan.Ready,plan.order,False⟩

theorem Default.run (g : Default rs p q ty) (cap : Nat) (first count rank : UInt64)
    (inside : first.toNat + count.toNat ≤ xs.size) (addressable : first.toNat + count.toNat ≤ UInt64.size)
    (valid : ∀ i, i < count.toNat → g.plan.Ready (contents xs (i+first.toNat))) :
    let w := window g.plan xs cap first count inside addressable
    ∃ fuel ok ys, Returns p pol fuel (Machine.frame q (publicArgs w xs rank.toNat)) m ok (publicArgs w ys rank.toNat) m ∧
      (ok = true ↔ rank.toNat < count.toNat) ∧ Result w rank.toNat ok ys := by
  let w := window g.plan xs cap first count inside addressable
  have policy : g.selection.range.engine.Accepts w := g.calls.policy rfl rfl
  obtain ⟨_,ok,ys,ran,post_⟩ := byOrder g.selection policy (w.valid valid) rank.toNat_lt
  obtain ⟨fuel,returns_⟩ := wrap g rfl ran
  exact ⟨fuel,ok,ys,returns_,post_.returns_iff id,post_⟩

end Select

end ViveProofs.Libraries.Resident
