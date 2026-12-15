-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Observations

/-! Read the operands needed by each raw instruction before overwriting its destination. Both successors observe equal memory and occupied cells. -/
namespace ViveProofs.Optimization.BitDemand
open Vive.Core

open Reference Vive.Core.BitDemand.Flow
variable {s t : Slots} {y n : Need} {m : Memory}

structure Outputs (yes no : Need) (u v : Effect) : Prop where
  status : u.ok = v.ok
  heap : u.mem = v.mem
  slots : Aligned (if u.ok then yes else no) u.slots v.slots

theorem Outputs.refl : Outputs y n e e := ⟨rfl,rfl,.same⟩

private theorem assigned (h : Aligned (keep y dst) s t) (equal : ValueBits (y dst) a b) :
    Outputs y n ⟨true,s.set! dst (some a),m⟩ ⟨true,t.set! dst (some b),m⟩ := ⟨rfl,rfl,h.set (.some equal)⟩

private theorem yes (h : Aligned y s t) : Outputs y n ⟨true,s,m⟩ ⟨true,t,m⟩ := ⟨rfl,rfl,h⟩
private theorem no (h : Aligned n s t) : Outputs y n ⟨false,s,m⟩ ⟨false,t,m⟩ := ⟨rfl,rfl,h⟩

theorem Aligned.clear (h : Aligned y s t) (loans : List Nat) :
    Aligned y (loans.foldl (fun state i => state.set! i none) s) (loans.foldl (fun state i => state.set! i none) t) := by
  induction loans generalizing s t with
  | nil => exact h
  | cons i rest ih => exact ih (h.reset .none)

def Matches (policy : RunPolicy) (m : Memory) (s t : Slots) (y n : Need) (op : Op) :=
  Together (Outputs y n) (runOp policy s m op) (runOp policy t m op)

private theorem assign (h : Aligned (keep y dst) s t) (word : Together (Operand a (y dst)) lhs rhs) :
    Together (Outputs y n) (lhs >>= fun x => .ok ⟨true,s.set! dst (some (.word x)),m⟩)
      (rhs >>= fun x => .ok ⟨true,t.set! dst (some (.word x)),m⟩) :=
  word.bind (fun _ _ r => .ok (assigned h (.word r.1)))

private theorem inputs_sufficient (l : Both (known a) x x') (r : Both (known b) z z') :
    Sufficient f mask x z x' z' (inputs f a b mask) := by
  unfold inputs
  split
  · subst mask
    exact fun _ _ => empty
  · exact sufficient l r

private theorem binary (h : Aligned (uses y n (.bin f dst a b)) s t) : Matches policy m s t y n (.bin f dst a b) := by
  have rhs := h.operand
  have lhs := h.rests.operand
  refine lhs.bind (fun _ _ l => rhs.bind (fun _ _ r => ?_))
  have same := inputs_sufficient (mask := y dst) (f := f) l.2 r.2
  exact .ok (assigned h.rests.rests (.word (same l.1 r.1)))

private theorem choose (h : Aligned (uses y n (.select op dst a b yes_ no_)) s t) :
    Matches policy m s t y n (.select op dst a b yes_ no_) := by
  have rest := h.rests.rests
  refine Together.shared h.rests.arg (fun i => Together.shared h.arg (fun j => ?_))
  split
  · exact assign rest.rests.rests rest.rests.operand
  · exact assign rest.rests.rests rest.operand

private theorem field (h : Aligned (uses y n (.byteLoad dst src i l)) s t) :
    Matches policy m s t y n (.byteLoad dst src i l) := by
  refine Together.shared (h.view src) (fun _ => Together.shared h.arg (fun _ => ?_))
  dsimp only
  split
  · exact .ok (no h.rests.right)
  · exact .ok (assigned h.rests.left .same)

private theorem slice (h : Aligned (uses y n (.octetLoad dst src i l)) s t) :
    Matches policy m s t y n (.octetLoad dst src i l) := by
  refine (live (h.cell src)).bind (fun a b r => ?_)
  cases r <;> try exact .error
  cases a <;> try exact .error
  refine Together.shared h.arg (fun _ => ?_)
  dsimp only
  split
  · exact .ok (no h.rests.right)
  · simp only [pure_bind]
    apply Together.shared
    · rfl
    · intro v; exact .ok (assigned h.rests.left .same)

private theorem store (h : Aligned (uses y n (.byteStore src i val l)) s t) :
    Matches policy m s t y n (.byteStore src i val l) := by
  refine Together.shared (h.view src) (fun v => Together.shared h.rests.arg (fun ix => Together.shared h.arg (fun w => ?_)))
  dsimp only
  cases decide (ix.toNat + l.bytes ≤ v.length ∧ w ≤ l.maxValue ∧ v.external)
  · exact .ok (no h.rests.rests.right)
  · exact .ok (yes h.rests.rests.left)

private theorem projectedWord (h : Aligned (update (keep y dst) src (y dst)) s t) :
    Matches policy m s t y n (.scalar dst (.project src ⟨true,[]⟩)) := by
  unfold Matches
  simp only [runOp,scalarResult,bind_assoc,pure_bind]
  exact (place h.observed true).bind (fun _ _ r => .ok (assigned h.retains r))

theorem transfer (h : Aligned (uses y n op) s t) : Matches policy m s t y n op := by
  unfold uses at h
  split at h
  · exact .ok (yes (h.clear _))
  · exact .ok (yes (h.set .none))
  · refine (live (h.cell _)).bind (fun _ _ r => ?_)
    exact .ok ⟨rfl,r.release m,h.set .none⟩
  · exact Together.shared (h.length _) (fun _ => .ok (assigned h .same))
  · exact assign h.rests h.operand
  · exact binary h
  · exact choose h
  · refine Together.shared h.rests.arg (fun i => Together.shared h.arg (fun j => ?_))
    refine .ok ⟨rfl,rfl,?_⟩
    split <;> first | exact h.rests.rests.left | exact h.rests.rests.right
  · exact field h
  · exact slice h
  · exact store h
  · exact projectedWord h
  · exact (place h.observed false).bind (fun _ _ r => .ok (assigned h.retains (.ref r)))
  · rw [h.equal]
    exact .same (fun _ => .refl) _

end ViveProofs.Optimization.BitDemand
