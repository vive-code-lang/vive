-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Fixed
import Vive.Core.Typing.Traversal
import Vive.Core.IR.Traversal

/-! An untouched home appears only in non-writing roles at a primitive instruction. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core SSA SSA.Builder
def Primitive : Vive.Core.Op → Prop
  | .call .. | .bank .cleanup => False
  | _ => True

def Changes : IR.Role → Prop
  | .write | .take | .clear | .update => True
  | _ => False

def Local (xs : List (IR.Role × Nat)) := ∀ j, (.actual,j) ∉ xs

set_option maxHeartbeats 1200000 in
theorem Primitive.local_ (op : Vive.Core.Op) (h : Primitive op) : Local (Typing.operands op).1 := by
  intro j
  cases op <;> try contradiction
  case' destination arg | object arg | host arg | protocol arg | bank arg | scalar _ arg => cases arg
  case' caseOf _ _ _ b | returnOctets _ _ b => cases b
  case' openWindow w => obtain ⟨a,b,c,d,s⟩ := w; cases s
  all_goals simp [Typing.Traversal.operands_eq,Operation.traverse,ScalarOp.traverse,Option.mapM,StateT.run_bind,StateT.run_pure,
    Typing.Traversal.recordSlot_run,Typing.Traversal.recordArg_run,Typing.Traversal.slots_run,Typing.Traversal.args_run] <;> split <;> simp

private theorem local_tail (h : Local (p::xs)) : Local xs := fun j mem => h j (List.mem_cons_of_mem _ mem)

private def Avoids (i : Nat) (xs : List (IR.Role × Nat)) := ∀ r, (r,i) ∈ xs → ¬Changes r

private theorem avoid (h : Avoids i xs) (ok : i ≠ j ∨ ¬Changes r) : Avoids i ((r,j)::xs) := by
  intro k mem bad
  rcases List.mem_cons.mp mem with here | tail
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj here
    exact (ok.resolve_left (by simp)) bad
  exact h _ tail bad

private theorem excluded (prim : Primitive op) :
    Keeps i (footprint deferred pc (.step op y n) rets clean calls retained).success →
      Local (Typing.operands op).1 → Avoids i (Typing.operands op).1 := by
  simp only [footprint,Id.run,Id.bind_eq,Id.pure_eq]
  split <;> try contradiction
  split <;> try contradiction
  apply Operation.foldOperands_rel op (fun (e : SiteEffects) (ps : Typing.Traversal.Indices) =>
    Keeps i e.success → Local ps.1 → Avoids i ps.1)
  · simp [Avoids]
  · intro role j e ps ih kept no
    have prev := local_tail no
    cases role
    case actual => exact (no j List.mem_cons_self).elim
    all_goals first
      | exact avoid (ih kept prev) (.inr id)
      | exact avoid (ih (keeps_cons.mp kept).2 prev) (.inl (keeps_cons.mp kept).1)
  intro arg e ps ih
  cases arg <;> exact ih

theorem Untouched.primitive (safe : Untouched d calls retained pc (.step op y n) i)
    (prim : Primitive op) (mem : (r,i) ∈ (Typing.operands op).1) : ¬Changes r :=
  excluded prim safe.1 (Primitive.local_ op prim) r mem

end ViveProofs.Optimization.Naming
