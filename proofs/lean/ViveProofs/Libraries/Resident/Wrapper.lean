-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Child

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Natural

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

theorem wrap {w : Window} (callee : Target p) (body : Body q (naturalBody callee.name) 2) (pol_ : w.policy = defaultPolicy)
    (ran : Returns p pol fuel (Machine.frame callee.proc (w.childArgs w.initial)) m ok (w.childArgs ys) after) :
    ∃ n, Returns p pol n (Machine.frame q (w.args w.initial)) m ok (w.args ys) after := by
  let b := w.bank w.initial Bank.empty
  let packedPolicy := b.set 3 (some defaultPolicy)
  apply StructuralKeys.Owned.returns
  refine Produces.start body (s := b) (n := 5) ?_ rfl
  refine At.advance (body.site 0) (ok := true) (after := m) (t := packedPolicy) rfl ?_
  refine At.advance (body.site 1) (ok := true) (after := m) (t := packedPolicy.set 4 w.policyRef) ?_ ?_
  · unfold Window.policyRef
    rw [pol_]
    rfl
  refine At.call callee (body.site 2) (·.set 0 (w.root ys)) ran rfl (by exact Nat.le_refl 4)
    (restore_set (by simp) rfl) ?_
  cases ok with
  | false =>
    refine At.clear (body.site 9) 4 rfl (At.jump (body.site 10) ?_)
    refine dropPolicy (body.site 5) rfl ?_
    exact At.finish (body.site 6) (w.args ys) rfl ⟨rfl,rfl,rfl⟩
  | true =>
    refine At.clear (body.site 7) 4 rfl (At.jump (body.site 8) ?_)
    refine dropPolicy (body.site 3) rfl ?_
    exact At.finish (body.site 4) (w.args ys) rfl ⟨rfl,rfl,rfl⟩

def fields (cap : Nat) (xs : Storage) (first count : UInt64) : Slots :=
  #[some (.buffer cap xs),word first,word count]

theorem arguments (w : Window) (xs : Storage) :
    w.args xs = fields w.cap xs w.first w.count := by
  unfold Window.args reg Window.n fields
  rw [show w.count.toNat.toUInt64 = w.count from UInt64.ofNat_toNat]

end Natural

end ViveProofs.Libraries.Resident
