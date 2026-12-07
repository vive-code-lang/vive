-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Assets
import Vive.Core.Reference.Provider.Environment

namespace Vive.Core.Reference.Provider
open FrameOccupancy Ownership

/-- A synchronous callback borrows the other inputs. Only the
    receiver can bring owning storage from the driver into its frame. -/
def receiverOnly (records : List Record) (d : Proc) :=
  decide (∀ i : Fin d.args.length, i.val ≠ 0 →
    disposable records (.data (Composition.layout records d.args[i].ty)) = true)

private theorem unowned (a : Asset) (found : d.args[j]? = some s) (nonzero : (j : Nat) ≠ 0)
    (eligible : receiverOnly records d = true) (shape : ∀ x, v = some x → stored records s.ty x) :
    a.slot v = 0 := by
  obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp found
  have light := of_decide_eq_true eligible ⟨j,inside⟩ nonzero
  cases v with
  | none => rfl
  | some x => exact omitted a (args := #[]) (fact := .data _) ⟨x,rfl,shape x rfl⟩ light

private theorem first_only (a : Asset) {slots : Slots}
    (others : ∀ j < slots.size, j ≠ 0 → a.slot slots[j]! = 0) :
    a.frame slots = a.slot slots[0]! := by
  have vacant : a.frame (slots.set! 0 none) = 0 := by
    apply weight.zero
    intro value member
    obtain ⟨i,h,eq⟩ := List.mem_iff_getElem.mp member
    have inside : i < slots.size := by simpa using h
    have position : (slots.set! 0 none)[i]! = value := by
      rw [getElem!_pos (slots.set! 0 none) i (show i < (slots.set! 0 none).size by simpa using h)]
      simpa only [Array.getElem_toList] using eq
    rw [← position]
    by_cases zero : i = 0
    · subst i; rw [CallInventory.value_eq_join]; simp [inside]
    · rw [set_other _ _ (Ne.symm zero)]; exact others i inside zero
  by_cases bound : 0 < slots.size
  · have sum := a.set slots bound none
    simp only [vacant,Asset.none,Nat.zero_add,Nat.add_zero] at sum
    exact sum.symm
  · simpa [Array.set!_eq_setIfInBounds,Array.setIfInBounds,bound,getElem!_neg slots 0 bound] using vacant

private theorem offered (a : Asset) (eligible : receiverOnly records d = true)
    (inputs : Composition.Inputs records d (callbackArgs driver args)) :
    a.frame (callbackArgs driver args) = a.slot driver[0]! := by
  rw [first_only]
  · simp [callbackArgs,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_append]
  intro j inside other
  rw [inputs.arity] at inside
  have hit := getElem?_pos d.args j inside
  apply unowned a hit other eligible
  intro item present
  have live := inputs.present _ _ hit
  rw [← CallInventory.value_eq_join,present] at live
  obtain ⟨_,same,typed⟩ := inputs.stored _ _ hit live.symm
  cases Option.some.inj (same.symm.trans present)
  exact typed

private theorem recovered (a : Asset) (eligible : receiverOnly records d = true)
    (done : Composition.Outputs records d args ok slots) :
    a.frame slots = a.slot slots[0]! := by
  apply first_only
  intro j inside other
  by_cases declared : j < d.args.length
  · have hit := getElem?_pos d.args j declared
    apply unowned a hit other eligible
    intro item present
    have live := done.returned.present _ _ hit
    rw [← CallInventory.value_eq_join,present] at live
    obtain ⟨_,same,typed⟩ := done.stored hit live.symm
    cases Option.some.inj (same.symm.trans present)
    exact typed
  · exact done.free a (by omega)

private theorem edits_balance (edits : Edits d args m after) :
    Balance (fun a => a.frame args) m (fun a => a.frame args) after := by
  rw [edits.confined.frame]
  exact ⟨Nat.le_refl _, fun a => by cases a <;> rfl⟩

def receiver : Machine.Stop → Option Value
  | .returned _ slots => slots[0]!
  | .fault _ => none

/-- On a fault the handler unwinds its receiver. The suspended driver's
    other slots are still owned, and the consumed context is no longer
    available to C or a second callback. -/
theorem callback_stop (cert : Composition.Certificate source p name true)
    (found : p.findProc? name = some q) (eligible : receiverOnly p.records q.decl = true)
    (nested : Accounted p inner) (input : Composition.Inputs p.records q.decl (callbackArgs s tail))
    (inside : 0 < s.size) (funded : Asset.capacity.frame s ≤ m.held)
    (ran : Execution p policy inner (Machine.frame q (callbackArgs s tail)) [] m host stop after final) :
    Balance (fun a => a.frame s) m (fun a => a.frame (s.set! 0 (receiver stop))) after := by
  have total (a : Asset) : assets (Machine.frame q (callbackArgs s tail)) [] a = a.slot s[0]! :=
    (a.entry q _).trans (offered a eligible input)
  have enough : assets (Machine.frame q (callbackArgs s tail)) [] .capacity ≤ m.held := by
    rw [total]
    exact Nat.le_trans (Asset.capacity.bounded inside) funded
  have balance := cert.execute found input ⟨_,.root,.entry⟩ enough nested ran
  refine ⟨balance.1, fun a => ?_⟩
  have flow := balance.2 a
  have last : remaining (.stop stop after) a = a.slot (receiver stop) := by
    cases stop with
    | fault _ => rfl
    | returned ok slots =>
      exact recovered a eligible (responds cert found nested.1 _ _ _ _ _ _ _ input ran)
  simp only [total,last] at flow
  have frame := a.set s inside (receiver stop)
  dsimp only
  omega

/-- A callback can edit or replace its owned receiver, allocate or
    release storage and then refuse. All assets retained outside the
    receiver are included when composing the next invocation. -/
theorem Invocations.balance (calls : Invocations p policy inner d handler args m host trace last mem final)
    (cert : Composition.Certificate source p name true) (found : p.findProc? name = some handler)
    (eligible : receiverOnly p.records handler.decl = true) (nested : Accounted p inner)
    (inside : 0 < args.size) (funded : Asset.capacity.frame args ≤ m.held) :
    Balance (fun a => a.frame args) m (fun a => a.frame last) mem := by
  induction calls with
  | finish edits => exact edits_balance edits
  | call edits _ supplied ran more ih =>
    have before := edits_balance edits
    have transfer := callback_stop cert found eligible nested supplied inside (before.funded funded) ran
    exact (before.trans transfer).trans (ih (by simpa using inside) (transfer.funded (before.funded funded)))

def Boundary.accounts (b : Boundary source p d) :=
  d.args.all (fun s => decide (neutral p.records d s)) &&
    match b.handler with
    | .plain _ => true
    | .callback q .. => receiverOnly p.records q.decl

/-- The declaration controls staging and the handler certificate covers
    the actual nested execution. The host provides no final counts. -/
theorem Boundary.balanced (b : Boundary source p d) (safe : b.accounts = true)
    (reply : b.reply policy inner args m host out final) (nested : Accounted p inner)
    (input : Composition.Inputs p.records d args) (funded : Asset.capacity.frame args ≤ m.held) :
    Ownership.Step args m out := by
  unfold Boundary.accounts at safe
  obtain ⟨posted,handler⟩ := Bool.and_eq_true_iff.mp safe
  unfold Boundary.reply at reply
  cases kind : b.handler with
  | plain no =>
    rw [kind] at reply
    exact reply.balanced input (by simp [selfContained,b.abi,no,posted])
  | callback q link cert =>
    rw [kind] at reply handler
    obtain ⟨trace,last,staged,calls,written,frame⟩ := reply
    have room : 0 < args.size := by
      rw [input.arity]
      obtain ⟨_,_,_,hit,_⟩ := Foreign.callback_context link.checked
      exact (List.getElem?_eq_some_iff.mp hit).1
    have returned := calls.balance cert link.found handler nested room funded
    have value := calls.typed link (responds cert link.found nested.1) (.start input)
    have remainder : Contract (stored p.records) d last out.mem out := ⟨⟨staged,written,frame⟩,.empty⟩
    have size : last.size = out.slots.size := by simp [value.typed.arity,frame,commit]
    apply returned.trans
    apply Ownership.same
    intro a
    apply equal_frames a size
    intro j inside
    rw [value.typed.arity] at inside
    have formal := getElem?_pos d.args j inside
    have safe := List.all_eq_true.mp posted d.args[j] (List.getElem_mem inside)
    exact remainder.neutral_slot value.typed formal (of_decide_eq_true safe) a

/-- Add a layer of synchronous drivers, each with an independently
    accounted callback environment. Closed handlers need no host law. -/
theorem accounted_environment (nested : Accounted p inner)
    (host : ∀ name callee leaf, Machine.findProc p name = .ok callee → callee.decl.nativeLeaf = some leaf →
      ∀ args m state out final, oracle leaf args m state out final →
        Composition.Inputs p.records callee.decl args →
        ∃ b : Boundary source p callee.decl, b.accounts = true ∧ b.reply policy inner args m state out final) :
    Accounted p oracle := by
  constructor
  · intro name callee leaf found native args m state out final ran inputs
    obtain ⟨b,_,answer⟩ := host _ _ _ found native _ _ _ _ _ ran inputs
    exact b.supply answer nested.1 inputs
  · intro name callee leaf found native args m state out final ran inputs funds
    obtain ⟨b,profile,answer⟩ := host _ _ _ found native _ _ _ _ _ ran inputs
    exact b.balanced profile answer nested inputs funds

end Vive.Core.Reference.Provider
