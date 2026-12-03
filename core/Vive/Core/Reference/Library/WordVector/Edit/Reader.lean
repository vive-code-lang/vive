-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Edit.Primitives
import Vive.Core.Reference.Library.WordVector.Edit.Dispose

/-! Certify the selected self-contained edit and disposal operations. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Edit
open Adapter

private def input : Frame := #[.object .original]
private def summary (c : Dispose.Certificate q) :
    Summary (env (q := .release) (s := s)) p (entry env q input) 0 :=
  ⟨true,#[.vacant],1,⟨3,3⟩,false,fun x => by
    change Returns _ _ (3+3*x.val.vec.len) _ _ _ _ _
    rw [Nat.add_comm]
    exact c.releases x.val.vec,by intro h; contradiction⟩

private def worker [DecidableEq Instr] (p : Checked) (q : Operation) (s : Bool) :
    Summarize (env (q := q) (s := s)) p := fun proc f m => do
  if h : q = .release ∧ m = 0 ∧ f = input then
    let d ← Dispose.certify? proc
    return h.1 ▸ h.2.1 ▸ h.2.2 ▸ summary d.down
  none

private theorem guard_ (x : Input .swapRemove s) : IR.Cmp.lt.eval x.val.a x.val.vec.len.toUInt64 = s := by
  have h : decide (x.val.a.toNat < x.val.vec.len) = s := x.property
  have le := cmp_lt x.val.a.toNat_lt x.val.valid.length
  simpa [h] using le

private theorem last (x : Input .swapRemove true) : x.val.vec.len.toUInt64 - 1 = x.val.vec.last.toUInt64 := by
  have h : x.val.a.toNat < x.val.vec.len := of_decide_eq_true x.property
  exact (UInt64.ofNat_sub (show 1 ≤ x.val.vec.len by omega)).symm

private def reader [DecidableEq Instr] (p : Checked) (q : Operation) (s : Bool) :
    Reader (env (q := q) (s := s)) p where
  worker := worker p q s
  primitive := primitive q s
  compare f a b := match f,a,b with
    | .lt,.ref .first,.ref .len =>
      if h : q = .swapRemove then some ⟨s,fun x => by subst q; exact guard_ x⟩ else none
    | _,_,_ => none
  calculate f a b := match f,a,b with
    | .sub,.ref .len,.lit n =>
      if h : q = .swapRemove ∧ s = true ∧ n = 1 then
        some ⟨.ref .last,fun x => by obtain ⟨rfl,rfl,rfl⟩ := h; exact last x⟩
      else none
    | _,_,_ => none

private def cases_ [DecidableEq Instr] (p : Checked) (q : Operation) : Cases q.spec Bool Mark State p where
  all := [false,true]
  covers := by intro s; cases s <;> decide
  classify := q.ok
  world _ := env
  pattern := pattern q
  meaning := meaning q
  reader := reader p q

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Certificate p proc q) :=
  Mutation.certify? (cases_ p q) proc q.arity

end Edit

end Vive.Core.Reference.Library.WordVector
