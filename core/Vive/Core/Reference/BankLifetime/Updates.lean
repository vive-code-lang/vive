-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Frames
import Vive.Core.Reference.Interleaving.Bank

namespace Vive.Core.Reference.BankLifetime
open System (Row Word)
open Scheduler (Activation)

variable {i : Nat} {ss us : Slots} {r t : Row} {a b : Activation}

/-- Updating an existing owner does not change which slot carries its token. -/
inductive Refresh : Slots → Slots → Prop where
  | same : Refresh s s
  | edited {i : Nat} (held : s[i]! = some (.owner token xs)) (more : xs.size ≤ ys.size) :
      Refresh s (s.set! i (some (.owner token ys)))

theorem Refresh.retains (h : Refresh ss us) : Retains ss us := by
  cases h with
  | same => exact .same _
  | edited held more => exact .set (.replace held more)

theorem Refresh.keeps (h : Refresh ss us) (slot : ss[i]! = some (.owner token xs)) :
    ∃ ys, us[i]! = some (.owner token ys) ∧ xs.size ≤ ys.size := by
  cases h with
  | same => exact ⟨xs,slot,Nat.le_refl _⟩
  | @edited _ ys _ j held more =>
    by_cases eq : j = i
    · subst j
      cases Option.some.inj (held.symm.trans slot)
      exact ⟨ys,by simp [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,Ownership.inFrame slot],more⟩
    · rw [Ownership.set_other _ _ eq]; exact ⟨xs,slot,Nat.le_refl _⟩

def stamp (r : Row) : Nat × Nat × Nat := (r.bank,r.next,epoch r)

def overlay (r : Row) : Option Value → Row
  | some (.word x) => {r with val := .word x}
  | some (.owner _ xs) => {r with val := .owner (epoch r) xs}
  | _ => {r with val := .vacant}

theorem physical_at (s : Slots) (banks : Array Row) (i : Nat) :
    (Scheduler.physical s banks)[i]? = banks[i]?.map (overlay · s[i]!) := by
  by_cases hi : i < banks.size
  · rw [getElem?_pos banks i hi,getElem?_pos _ _ (by simp [Scheduler.physical,hi])]
    simp only [Scheduler.physical,List.getElem_map,List.getElem_zipIdx,Nat.zero_add,Array.getElem_toList]
    rfl
  · rw [getElem?_neg banks i hi,getElem?_neg _ _ (by simp [Scheduler.physical,hi])]
    rfl

theorem overlay_name (r : Row) (v : Option Value) :
    (overlay r v).bank = r.bank ∧ (overlay r v).next = r.next := by
  unfold overlay; split <;> exact ⟨rfl,rfl⟩

def Rebuilt (a : Activation) (bs : Array Row) : Prop :=
  bs.toList.map stamp = (Scheduler.physical a.frame.slots a.banks).map stamp

theorem Rebuilt.width (h : Rebuilt a bs) : bs.size = a.banks.size := by
  simpa [Scheduler.physical] using congrArg List.length h

private theorem Rebuilt.at (h : Rebuilt a bs) (i : Nat) :
    bs[i]?.map stamp = a.banks[i]?.map (fun r => stamp (overlay r a.frame.slots[i]!)) := by
  have same := congrArg (fun rs : List (Nat × Nat × Nat) => rs[i]?) h
  simp only [List.getElem?_map,Array.getElem?_toList,physical_at,Option.map_map,Function.comp_def] at same
  exact same

theorem Rebuilt.fixed (h : Rebuilt a b.banks) (values : Retains a.frame.slots b.frame.slots) :
    Fixed a.frame.slots a.banks b.frame.slots b.banks := by
  intro i t found
  have same := h.at i
  rw [found,Option.map_some'] at same
  obtain ⟨r,origin,eq⟩ := Option.map_eq_some.mp same.symm
  obtain ⟨name,ptr⟩ := overlay_name r a.frame.slots[i]!
  simp only [stamp,Prod.mk.injEq,name,ptr] at eq
  refine ⟨r,origin,eq.1,eq.2.1,?_⟩
  intro id ys slot
  obtain ⟨xs,held,extent⟩ := values i id _ slot
  exact ⟨xs,held,by simpa [held,overlay,epoch] using eq.2.2,extent⟩

theorem Rebuilt.evolution (h : Rebuilt a b.banks) (values : Retains a.frame.slots b.frame.slots) :
    Later a b :=
  (h.fixed values).evolution

theorem Rebuilt.keeps (h : Rebuilt a b.banks) (values : Refresh a.frame.slots b.frame.slots)
    (loc : Locates key realm a i token xs) :
    ∃ ys, Locates key realm b i token ys ∧ xs.size ≤ ys.size := by
  obtain ⟨ys,held,size⟩ := values.keeps loc.backing
  obtain ⟨r,source,name,age⟩ := loc.bank
  have same := h.at i
  simp only [source,Option.map_some',loc.backing,overlay] at same
  obtain ⟨t,origin,eq⟩ := Option.map_eq_some.mp same
  simp only [stamp,Prod.mk.injEq] at eq
  exact ⟨ys,⟨held,loc.realm,⟨t,origin,name.trans eq.1.symm,age.trans eq.2.2.symm⟩,Nat.lt_of_lt_of_le loc.within size⟩,size⟩

inductive Payload : IR.Bank → Prop where
  | save : Payload (.save k arg)
  | views : Payload (.views k regions)
  | copy : Payload (.copy k off j start n)

private theorem view_stamp (ok : System.runView? p r choice = some t) : stamp t = stamp r := by
  unfold System.runView? at ok
  split at ok <;> try contradiction
  rename_i e xs live
  split at ok <;> try contradiction
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some.mp ok
  simp [stamp,epoch,live]

theorem noNewStamp {rows : List Row} (slot : rows[i]? = some r) (unchanged : stamp t = stamp r) :
    (rows.set i t).map stamp = rows.map stamp := by
  obtain ⟨room,rfl⟩ := List.getElem?_eq_some_iff.mp slot
  rw [List.map_set,unchanged]
  have enough : i < (rows.map stamp).length := by simpa
  rw [← List.getElem_map (h := enough),List.set_getElem_self]

private theorem Payload.stamps (kind : Payload op)
    (read : System.exec op.model rows choice = some (ok,updated)) :
    updated.map stamp = rows.map stamp := by
  cases kind
  case save =>
    simp only [IR.BankOp.model,System.exec,Option.bind_eq_bind] at read
    obtain ⟨_,index,read⟩ := Option.bind_eq_some.mp read
    obtain ⟨_,_,read⟩ := Option.bind_eq_some.mp read
    cases read
    exact noNewStamp index rfl
  case views =>
    simp only [IR.BankOp.model,System.exec,Option.bind_eq_bind] at read
    obtain ⟨_,index,read⟩ := Option.bind_eq_some.mp read
    split at read <;> try contradiction
    split at read
    · rename_i fresh success
      cases read
      exact noNewStamp index (view_stamp success)
    · cases read; rfl
  case copy =>
    simp only [IR.BankOp.model,System.exec,Option.bind_eq_bind] at read
    obtain ⟨_,index,read⟩ := Option.bind_eq_some.mp read
    obtain ⟨_,_,read⟩ := Option.bind_eq_some.mp read
    obtain ⟨_,_,read⟩ := Option.bind_eq_some.mp read
    obtain ⟨_,_,read⟩ := Option.bind_eq_some.mp read
    obtain ⟨_,_,read⟩ := Option.bind_eq_some.mp read
    split at read <;> try contradiction
    split at read
    · rename_i fresh success
      cases read
      obtain ⟨_,_,_,before,rfl⟩ := System.copy_owner success
      apply noNewStamp index
      simp [stamp,epoch,before]
    · cases read; rfl

theorem Payload.rebuilt (kind : Payload op)
    (ran : Scheduler.runBank cfg a w op y n = .ok (.active b,z)) : Rebuilt a b.banks := by
  simp only [Scheduler.runBank] at ran
  split at ran <;> try contradiction
  rename_i ok rows read
  have stamped := kind.stamps read
  cases kind <;> cases ok <;> simp only [Bool.false_eq_true,↓reduceIte] at ran
  all_goals repeat' first | cases ran; simpa [Rebuilt] using stamped | split at ran <;> try contradiction

theorem Payload.refresh (kind : Payload op)
    (ran : Scheduler.runBank cfg a w op y n = .ok (.active b,z)) : Refresh a.frame.slots b.frame.slots := by
  cases Interleaving.Hosted.bank_step ran with
  | advance observed _ _ =>
    cases kind <;> cases observed <;> first
      | exact .same
      | exact .edited (by assumption) (by omega)

/-- Bank views and copies preserve every live locator, through either
    branch, including a copy with overlapping source and destination. -/
theorem Payload.step (kind : Payload op)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.bank op) y n))
    (ran : Scheduler.active p cfg policy a w = .ok (.active b,z)) :
    Later a b ∧ ∀ key realm i token xs, Locates key realm a i token xs →
      ∃ ys, Locates key realm b i token ys ∧ xs.size ≤ ys.size := by
  simp only [Scheduler.active,Interleaving.hit site] at ran
  have rebuilt := kind.rebuilt ran
  have updated := kind.refresh ran
  exact ⟨rebuilt.evolution updated.retains,fun _ _ _ _ _ old => rebuilt.keeps updated old⟩

end Vive.Core.Reference.BankLifetime
