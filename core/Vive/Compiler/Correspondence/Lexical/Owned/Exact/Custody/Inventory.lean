-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Custody.Reservations

/-!
# Physical receipts in suspended-frame order

Each saved caller has an ordered inventory of owners, host
handles and storage capacity. Its amounts agree with the
caller’s lexical reservation at every identity. Applying the
inventories from innermost to outermost gives the whole memory
after the physical unwind.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Custody

open Core Reference
open Paths (Location Focus Event)
open Interruption (Stack Origin Pending)
open Reference.Ownership (Asset)
open Destruction (Inventory)

variable {g : Checked} {ctx : Session g σ} {p : Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}

def amounts (inv : Inventory) : Stock := fun a => a.units inv

def apply (releases : List Inventory) (m : Memory) := releases.foldl (fun state inv => inv.apply state) m

private theorem items (vs : List Value) :
    ∃ inv : Inventory, (∀ a : Asset, a.units inv = weight a.value vs) ∧
      (∀ m, inv.apply m = vs.foldl (fun state v => release v state) m) := by
  induction vs with
  | nil => exact ⟨{},fun a => a.empty,by simp [Inventory.apply]⟩
  | cons v tail ih =>
    obtain ⟨head,held⟩ := Destruction.inventory_exists v
    obtain ⟨rest,count,used⟩ := ih
    refine ⟨head.followedBy rest,?_,?_⟩
    · intro a
      simp only [Asset.combined,weight.cons,Asset.account a held,count]
    · intro m
      rw [List.foldl_cons,Destruction.release_inventory held,←used]
      simp [Inventory.followedBy,Inventory.apply,Array.append_assoc,Nat.sub_sub]

private theorem frame (saved : Machine.Continuation) :
    ∃ inv : Inventory, amounts inv = stock saved ∧ ∀ m, inv.apply m = ParallelReturn.unwind [saved] m := by
  let slots := saved.caller.slots.toList.filterMap id
  obtain ⟨inv,count,spent⟩ := items slots.reverse
  refine ⟨inv,?_,?_⟩
  · funext a
    change a.units inv = _
    rw [count,weight.perm _ (List.reverse_perm slots)]
    exact a.filter _
  · simpa [slots,ParallelReturn.unwind,Destruction.unwindValues] using spent

theorem inventories (ks : Stack) : ∃ releases, releases.map amounts = ks.map stock ∧ apply releases = ParallelReturn.unwind ks := by
  induction ks with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons saved tail ih =>
    obtain ⟨inv,each,step⟩ := frame saved
    obtain ⟨out,all,done⟩ := ih
    refine ⟨inv :: out,by simp [each,all],?_⟩
    funext m
    change apply out (inv.apply m) = _
    rw [step,done]
    simp [ParallelReturn.unwind,Destruction.unwindValues]

def Fits (input : Focus σ) (events : List (Event σ)) (origin : Origin σ) (releases : List Inventory) :=
  releases.map amounts = reserves input input origin events

theorem releases (credit : Funding ctx) (proof : Interruption.Unwind p ctx (Location.initial ctx) events origin stack msg) :
    ∃ bills, Fits (Interruption.Input ctx) events origin bills ∧ apply bills = ParallelReturn.unwind stack := by
  obtain ⟨receipts,stocks,run⟩ := inventories stack
  exact ⟨receipts,stocks.trans (unwind credit proof).symm,run⟩

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Custody
