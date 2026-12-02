-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.ElisionProof
import Vive.Core.CountedAccessBounds

namespace Vive.Core.IndexedRows
open Optimizer Optimizer.Elision Reference

def Need.passes (limit : Nat) (init : Slots) (need : Need) : Prop :=
  match need.capacity with
  | .bytes v => limit ≤ Loops.Incoming.length init v / need.stride
  | .word arg => ∃ w, readArg init arg = .ok w ∧ limit ≤ w.toNat / need.stride

theorem Plan.enter (r : Plan) (s : Loops.Spine p) (stop : readArg init s.limit = .ok n)
    (gate : ∀ need ∈ r.needs, need.passes n.toNat init) : (r.scope s).entry.Holds init := by
  intro f h
  obtain ⟨need,member,rfl⟩ := List.mem_map.mp h
  have passed := gate need member
  unfold Need.condition Need.passes at *
  cases mode : need.capacity <;> simp only [mode,Form.eval_plus,operand stop,Int.neg_mul] at passed ⊢
  · rename_i v
    have fit := Nat.le_trans (FixedGroups.quotient_extent _ _ _ passed) (length_le init v)
    simp only [Form.eval_term,values,Int.mul_comm (↑need.stride : Int),← Int.natCast_mul]
    omega
  · obtain ⟨w,read,size⟩ := passed
    have fit := FixedGroups.quotient_extent _ _ _ size
    simp only [operand read,Int.mul_comm (↑need.stride : Int),← Int.natCast_mul]
    omega

theorem Plan.bound (loop : CountedAccess.Loop p stored) (selected : loop.rows = some r)
    (used : pc ∈ r.reads) (code : p.code[pc]?.bind Access.atInstr = some a)
    (shape : p.decl.slots.length ≤ init.size) (stop : readArg init loop.limit = .ok n)
    (gate : ∀ need ∈ r.needs, need.passes n.toNat init)
    (path : (r.scope loop.toSpine).Path p policy init pc s)
    (index : readArg s a.index = .ok v) (storage : Storage s a.owner a.kind size) :
    v.toNat + a.width ≤ size := by
  obtain ⟨c,checked,_⟩ := (loop.checked r selected).2
  have hit := List.all_eq_true.mp checked pc used
  simp only [code,Option.any_some] at hit
  exact c.safe_at (c.guarded (r.enter _ stop gate) shape path) hit index storage.extent

theorem Plan.test (loop : CountedAccess.Loop p stored) (selected : loop.rows = some r)
    (used : pc ∈ r.tests) (code : p.code[pc]? = some (.step (.cmp cmp i j) yes no))
    (shape : p.decl.slots.length ≤ init.size) (stop : readArg init loop.limit = .ok n)
    (gate : ∀ need ∈ r.needs, need.passes n.toNat init)
    (path : (r.scope loop.toSpine).Path p policy init pc s)
    (left_ : readArg s i = .ok x) (right_ : readArg s j = .ok y) : cmp.eval x y := by
  obtain ⟨c,_,checked⟩ := (loop.checked r selected).2
  have hit := List.all_eq_true.mp checked pc used
  have here := c.guarded (r.enter _ stop gate) shape path
  cases cmp <;> simp only [code,Option.bind,predicate,Option.any_some] at hit <;> try contradiction
  all_goals
    have h := Row.consequence here hit
    simp only [Rule.order,Form.eval_plus,Form.eval_literal,operand left_,operand right_] at h
    simp only [IR.Cmp.eval,decide_eq_true_eq,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le]
    omega

end Vive.Core.IndexedRows
