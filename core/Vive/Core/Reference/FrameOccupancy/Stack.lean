-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Destruction.Stack
import Vive.Core.Reference.FrameOccupancy.Moving

namespace Vive.Core.Reference.Ownership
open Machine Destruction

noncomputable def assets (f : Frame) (stack : List Continuation) (a : Asset) :=
  a.frame f.slots + weight (fun k => a.frame k.caller.slots) stack

noncomputable def remaining : Next → Asset → Nat
  | .next f stack _, a => assets f stack a
  | .stop (.returned _ slots) _, a => a.frame slots
  | .stop (.fault _) _, _ => 0

def memory : Next → Memory
  | .next _ _ m | .stop _ m => m

private theorem Asset.entries (a : Asset) (es : List (Value × Inventory)) (initial : Inventory)
    (valid : ∀ e ∈ es, Holds e.1 e.2) :
    a.units (es.foldl (fun t e => t.followedBy e.2) initial) =
      a.units initial + weight a.value (es.map Prod.fst) := by
  induction es generalizing initial with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons,ih _ (fun x h => valid x (.tail _ h))]
    simp [account a (valid e (.head _)),Nat.add_assoc]

private theorem Asset.frames (a : Asset) (fs : List Frame) :
    weight a.value (unwindValues fs) = weight (fun f => a.frame f.slots) fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change weight a.value ((f.slots.toList.filterMap id).reverse ++ unwindValues fs) = _
    rw [weight.append,ih,weight.cons,weight.perm _ (List.reverse_perm _),filter]
    rfl

theorem Asset.stack {stack : List Continuation} (a : Asset) (valid : Accounts (f.unwinding :: stack.map Continuation.unwinding) es) :
    a.units (total es) = assets f stack a := by
  rw [total,entries _ _ _ valid.2,empty,Nat.zero_add,valid.1,frames,weight.cons]
  have same (g : Frame) : a.frame g.unwinding.slots = a.frame g.slots :=
    weight.perm a.slot (Cleanup.orderedSlots_perm _ _)
  simp [assets,weight,List.map_map,Function.comp_def,Continuation.unwinding,same]

theorem fault (site : f.proc.code[f.pc]? = some .fault) (funds : assets f stack .capacity ≤ m.held)
    (ran : advance p policy f stack m = .ok out) :
    Balance (assets f stack) m (remaining out) (memory out) := by
  obtain ⟨entries,valid⟩ := stack_accounts (f.unwinding :: stack.map Continuation.unwinding)
  obtain ⟨_,done⟩ := fault_inventory p policy f stack m site valid
  cases Except.ok.inj (ran.symm.trans done)
  have enough : (total entries).capacity ≤ m.held := by
    change Asset.capacity.units (total entries) ≤ _
    rwa [Asset.stack _ valid]
  exact ⟨Nat.le_refl _,fun a => by
    have disposed := a.dispose enough
    rw [a.stack valid] at disposed
    simp only [remaining,memory,Nat.zero_add]
    omega⟩

end Vive.Core.Reference.Ownership
