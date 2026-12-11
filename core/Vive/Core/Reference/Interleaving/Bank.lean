-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Scheduler.Execution
import Vive.Core.Reference.Provider.Scheduled
import Vive.Core.Reference.FrameOccupancy.Allocation
import Vive.SystemView

namespace Vive.Core.Reference.Interleaving.Hosted
open Scheduler (Activation Task World)
open Ownership (Asset Balance)

inductive Clears : Slots → Memory → Slots → Memory → Prop where
  | done : Clears s m s m
  | release (old : s[i]! = some item)
      (rest : Clears (s.set! i none) (Reference.release item m) t n) : Clears s m t n
  | vacant (empty : s[i]! = none) (rest : Clears (s.set! i none) m t n) : Clears s m t n

theorem Clears.balance (h : Clears s m t n) (funded : Asset.capacity.frame s ≤ m.held) :
    Balance (fun a => a.frame s) m (fun a => a.frame t) n := by
  induction h with
  | done => exact ⟨Nat.le_refl _,fun _ => rfl⟩
  | release held _ ih =>
    have freed := Ownership.drop_value funded held
    exact freed.trans (ih (freed.funded funded))
  | @vacant _ _ m _ _ empty _ ih =>
    have same := Ownership.preserved (m := m) (ok := true) (fun a => a.replace (congrArg a.slot empty))
    exact same.trans (ih (same.funded funded))

theorem Clears.backing (h : Clears s m t n) : n.regions = m.regions ∧ n.vacantRegions = m.vacantRegions := by
  induction h with
  | done => exact ⟨rfl,rfl⟩
  | vacant _ _ ih => exact ih
  | @release _ _ item _ _ _ _ _ ih =>
    obtain ⟨_,inv⟩ := Destruction.inventory_exists item
    rw [Destruction.release_inventory inv] at ih
    exact ih

inductive Update : Op → Slots → Memory → Slots → Memory → Prop where
  | same (plain : op ≠ .bank .cleanup) : Update op s m t m
  | cleanup (released : Clears s m t n) : Update (.bank .cleanup) s m t n

theorem Update.backing (h : Update op s m t n) : n.regions = m.regions ∧ n.vacantRegions = m.vacantRegions := by
  cases h with
  | same => exact ⟨rfl,rfl⟩
  | cleanup effect => exact effect.backing

def Scoped (op : IR.Bank) (s : Slots) (ok : Bool) : Prop :=
  ∀ i body, op = .views i body → ok = true →
    ∃ token cells, s[i]! = some (.owner token cells) ∧ body.raceFree (System.rootView cells.size)

inductive BankStep (op : IR.Bank) (a : Activation) (w : World) (yes no : Nat) : Task → World → Prop
  | advance (observed : Provider.Observed a.frame.proc.decl (.bank op) a.frame.slots ok slots)
      (effects : Update (.bank op) a.frame.slots w.memory slots memory) (views : Scoped op a.frame.slots ok)
      (width : banks.size = a.banks.size) :
      BankStep op a w yes no (.active {a with frame := {a.frame with pc := if ok then yes else no,slots},banks})
        {w with memory}

private theorem execution_width {op : IR.Bank} (ran : System.exec op.model (Scheduler.physical slots banks) env = some (ok,rows)) :
    rows.toArray.size = banks.size := by
  cases op <;> simp only [IR.BankOp.model,System.exec,Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def] at ran
  case' save => obtain ⟨_,_,_,_,ran⟩ := ran
  case' restore | views => obtain ⟨_,_,ran⟩ := ran
  case' copy => obtain ⟨_,_,_,_,_,_,_,_,_,_,ran⟩ := ran
  all_goals repeat' split at ran
  all_goals cases ran <;> simp [System.putWord]

open Scheduler (Sweep restoreRow)
open ValueInputs (BankSlot bankSlot)

private theorem Clears.pop (rest : Clears (s.set! i none) (releaseSlot s[i]! m) t n) :
    Clears s m t n := by
  cases was : s[i]! <;> rw [was] at rest
  · exact .vacant was rest
  · exact .release was rest

/-- The slot and resource effects do not depend on how restored banks are represented. -/
theorem sweep_releases (d : Proc) (restore : α → Nat → α) (xs : List (Slot × Nat)) (s : Sweep α) :
    let out := (xs.map (bankSlot d)).foldl (Sweep.step restore) s
    out.slots = moveArgs s.slots (xs.filterMap (Provider.clearing d)) ∧
      Clears s.slots s.memory out.slots out.memory := by
  induction xs generalizing s with
  | nil => exact ⟨rfl, .done⟩
  | cons item xs ih =>
    simp only [List.map_cons, List.foldl_cons, List.filterMap_cons]
    obtain ⟨values, rest⟩ := ih (Sweep.step restore s (bankSlot d item))
    constructor
    · rw [values]
      cases held : ValueInputs.retained d item.2 <;> cases kind : ValueInputs.bankType item.1.ty <;>
        simp [Sweep.step, bankSlot, Provider.clearing, ValueInputs.BankSlot.clear?, ValueInputs.clears, held, kind, moveArgs]
    · cases held : ValueInputs.retained d item.2 <;> cases kind : ValueInputs.bankType item.1.ty <;>
        simp only [Sweep.step, bankSlot, held, kind, Bool.false_eq_true, ↓reduceIte] at rest ⊢ <;>
        first | exact rest | exact rest.pop

theorem step_rows (restore : α → Nat → α) (s : Sweep α) (slot : BankSlot) :
    (Sweep.step restore s slot).rows = if slot.held then restore s.rows slot.index else s.rows := by
  rcases slot with ⟨i, ty, held⟩
  simp only [Sweep.step]
  cases held <;> cases ValueInputs.bankType ty <;> rfl

theorem step_size (old : Array System.Row) (s : Sweep (Array System.Row)) (slot : BankSlot) :
    (Sweep.step (restoreRow old) s slot).rows.size = s.rows.size := by
  rw [step_rows]
  split <;> simp [restoreRow, Array.set!_eq_setIfInBounds]

private theorem cleanup (ran : Scheduler.runBank cfg a w .cleanup y n = .ok (next,v)) :
    BankStep .cleanup a w y n next v := by
  simp only [Scheduler.runBank, IR.BankOp.model, System.exec, Option.pure_def, if_true] at ran
  cases ran
  let d := a.frame.proc.decl
  let rows := ((Scheduler.physical a.frame.slots a.banks).map System.Row.kill).toArray
  let out := Scheduler.sweep d a.banks rows w.memory a.frame.slots
  have width : out.rows.size = a.banks.size := by
    unfold out Scheduler.sweep ValueInputs.foldBanks
    apply (ValueInputs.bankLayout d).foldlRecOn (motive := fun (s : Sweep (Array System.Row)) => s.rows.size = a.banks.size)
    · simp [rows]
    · exact fun s h slot _ => (step_size a.banks s slot).trans h
  obtain ⟨values, effects⟩ := sweep_releases d (restoreRow a.banks) d.slots.zipIdx ⟨rows,w.memory,a.frame.slots⟩
  have slots : out.slots = moveArgs a.frame.slots (Provider.cleanup d) := values
  have event : Provider.Observed d (.bank .cleanup) a.frame.slots true out.slots := by
    rw [slots]
    exact .cleared
  exact .advance event (.cleanup effects) (by simp [Scoped]) width

private theorem copy_owner {dst src row : System.Row} (h : dst.copy? src d s n = some row) :
    ∃ old e new, dst.val = .owner e old ∧ row.val = .owner e new ∧ new.size = old.size := by
  cases hd : dst.val <;> cases hs : src.val <;> simp [System.Row.copy?,hd,hs] at h
  obtain ⟨_,_,rfl⟩ := h
  exact ⟨_,_,_,rfl,rfl,by simp; omega⟩

theorem physical_owner {i : Nat} (slot : slots[i]! = some (.owner token xs))
    (atIndex : (Scheduler.physical slots banks)[i]? = some row) : ∃ e, row.val = .owner e xs := by
  rw [Scheduler.physical_at,slot] at atIndex
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some.mp atIndex
  exact ⟨_,rfl⟩

private theorem installed {i : Nat} {states : System.State} {new : System.Row}
    (slot : states[i]? = some old) (issued : updated = states.set i new)
    (value : (updated.toArray[i]?.getD fallback).val = .owner e ys) : new.val = .owner e ys := by
  have inside := (List.getElem?_eq_some_iff.mp slot).1
  simpa [issued,List.getElem?_toArray,inside] using value

private theorem viewed {i : Nat} {regions : Vive.Memory.Program}
    (ran : System.exec (.views i regions) (Scheduler.physical slots banks) decision = some (true,rows))
    (slot : slots[i]! = some (.owner token old))
    (value : (rows.toArray[i]?.getD fallback).val = .owner epoch fresh) :
    fresh.size = old.size ∧ regions.raceFree (System.rootView old.size) := by
  simp only [System.exec] at ran
  cases index : (Scheduler.physical slots banks)[i]? <;> simp only [index,bind,Option.bind] at ran
  · contradiction
  rename_i row
  obtain ⟨e,held⟩ := physical_owner slot index
  split at ran <;> try contradiction
  split at ran
  rotate_left
  · cases ran
  rename_i result ok
  obtain ⟨_,_,_,before,after,size⟩ := System.runView_owner ok
  have returned := installed index (congrArg Prod.snd (Option.some.inj ran)).symm value
  cases before.symm.trans held
  cases after.symm.trans returned
  obtain ⟨_,_,initial,_,safe,_⟩ := System.runView_sound ok
  cases initial.symm.trans held
  exact ⟨size,safe⟩

private theorem copied {i : Nat}
    (ran : System.exec (.copy i off src fromPos count) (Scheduler.physical slots banks) decision = some (true,rows))
    (slot : slots[i]! = some (.owner token old))
    (value : (rows.toArray[i]?.getD fallback).val = .owner epoch fresh) : fresh.size = old.size := by
  simp only [System.exec,Option.bind_eq_bind] at ran
  obtain ⟨_,index,ran⟩ := Option.bind_eq_some.mp ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some.mp ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some.mp ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some.mp ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some.mp ran
  obtain ⟨e,held⟩ := physical_owner slot index
  split at ran <;> try contradiction
  split at ran
  rotate_left
  · cases ran
  rename_i result ok
  obtain ⟨_,_,_,before,after,size⟩ := copy_owner ok
  have returned := installed index (congrArg Prod.snd (Option.some.inj ran)).symm value
  cases before.symm.trans held
  cases after.symm.trans returned
  exact size

theorem bank_step (ran : Scheduler.runBank cfg a w op y n = .ok (next,v)) : BankStep op a w y n next v := by
  cases op with
  | cleanup => exact cleanup ran
  | save bank arg =>
    simp only [Scheduler.runBank,IR.BankOp.model] at ran
    split at ran <;> try contradiction
    rename_i b rows run
    have success : b = true := by
      simp only [System.exec,Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def] at run
      obtain ⟨_,_,_,_,done⟩ := run
      exact congrArg Prod.fst (Option.some.inj done).symm
    subst b; cases ran
    exact .advance .save (.same (by simp)) (by simp [Scoped]) (execution_width (op := .save bank arg) run)
  | restore dst bank =>
    simp only [Scheduler.runBank,IR.BankOp.model] at ran
    split at ran <;> try contradiction
    rename_i tag rows read
    have width := execution_width (op := .restore dst bank) read
    cases tag
    · cases ran; exact .advance .missing (.same (by simp)) (by simp [Scoped]) width
    simp only [if_true] at ran
    split at ran <;> try contradiction
    cases ran; exact .advance .restored (.same (by simp)) (by simp [Scoped]) width
  | views | copy =>
    simp only [Scheduler.runBank,IR.BankOp.model] at ran
    split at ran <;> try contradiction
    rename_i tag rows read
    first | have width := execution_width (op := .views _ _) read | have width := execution_width (op := .copy _ _ _ _ _) read
    cases tag
    · cases ran
      first | exact .advance .noView (.same (by simp)) (by simp [Scoped]) width |
        exact .advance .noCopy (.same (by simp)) (by simp [Scoped]) width
    simp only [if_true] at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    rename_i token old input _ epoch fresh result
    cases ran
    simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] at result
    first
    | obtain ⟨length,free⟩ := viewed read input result
      refine .advance (.viewed input length) (.same (by simp)) ?_ width
      intro i body op _
      cases op
      exact ⟨_,_,input,free⟩
    | exact .advance (.copied input (copied read input result)) (.same (by simp)) (by simp [Scoped]) width

end Vive.Core.Reference.Interleaving.Hosted
