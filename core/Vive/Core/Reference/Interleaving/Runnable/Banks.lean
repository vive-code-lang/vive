-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.System.State
import Vive.Core.Reference.Interleaving.Runnable.Alignment
import Vive.Core.Reference.FrameOccupancy.Ready.Operands

/-! Bank operations see physical words and owners from the current
    frame. Empty scratch, invalid indices and rejected views all have
    ordinary outcomes. -/
namespace Vive.Core.Reference.Interleaving.Runnable
open Scheduler (Activation World physical)
open FrameOccupancy.Composition

variable {a : Activation} {w : World}

def BankOperands (row : Facts) : IR.Bank → Prop
  | .save bank word => bank < row.size ∧ WordOperand row word
  | .restore dst bank => dst < row.size ∧ bank < row.size
  | .copy d off s start count => row[d]!.fits .owner ∧ row[s]!.fits .owner ∧
      WordOperand row off ∧ WordOperand row start ∧ WordOperand row count
  | .views slot _ => row[slot]!.fits .owner
  | .cleanup => True

instance (row op) : Decidable (BankOperands row op) := by cases op <;> unfold BankOperands <;> infer_instance

private theorem physical_bound (seen : Matches rs args row a.frame.slots) (size : Aligned a) (bound : i < row.size) :
    i < (physical a.frame.slots a.banks).length := by
  simpa only [physical,List.length_map,List.length_zipIdx,Array.length_toList,←size.1,←seen.size] using bound

private theorem word (seen : Matches rs args row a.frame.slots) (size : Aligned a) (valid : WordOperand row arg) :
    ∃ n, arg.eval (physical a.frame.slots a.banks) = some n := by
  cases arg with
  | lit n => exact ⟨n,rfl⟩
  | reg i =>
    obtain ⟨_,v,typed⟩ := Fact.shaped (seen.slot i) valid
    cases typed with
    | @word n =>
      have bound := physical_bound seen size (seen.size.symm ▸ Ownership.inFrame v)
      refine ⟨n,?_⟩
      rw [IR.Arg.eval,System.getWord?,getElem?_pos (physical a.frame.slots a.banks) i bound]
      simp only [physical,List.getElem_map,
        List.getElem_zipIdx,Nat.zero_add,v,bind,Option.bind]

private theorem owner {i : Nat} (seen : Matches rs args row a.frame.slots) (size : Aligned a) (valid : row[i]!.fits .owner) :
    ∃ token xs r epoch, a.frame.slots[i]! = some (.owner token xs) ∧
      (physical a.frame.slots a.banks)[i]? = some r ∧ r.val = .owner epoch xs := by
  obtain ⟨_,v,typed⟩ := Fact.shaped (seen.slot i) valid
  cases typed
  have bound := physical_bound seen size (seen.size.symm ▸ Ownership.inFrame v)
  have idx := getElem?_pos (physical a.frame.slots a.banks) i bound
  obtain ⟨_,ok⟩ := Hosted.physical_owner v idx
  exact ⟨_,_,_,_,v,idx,ok⟩

private instance : Inhabited System.Row := ⟨System.Row.empty 0⟩

private theorem put {s : System.State} (bound : dst < s.length) :
    (System.putWord s dst x).toArray[dst]!.val = .word x := by
  rw [System.putWord,System.modify_eq_set_of_slot (getElem?_pos s dst bound)]
  simp [bound,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

private theorem install {s : System.State} {i : Nat} (idx : s[i]? = some old) : ((s.set i value)[i]?).getD other = value := by
  have bound := (List.getElem?_eq_some_iff.mp idx).1
  simp [bound,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

private abbrev Rows := MProd (Array System.Row) (MProd Memory Slots)

private theorem cleanup : (Scheduler.runBank cfg a w .cleanup y n).isOk := by
  simp only [Scheduler.runBank,IR.BankOp.model,System.exec,Option.pure_def,if_true]
  generalize eq : (forIn (_ : List (Slot × Nat)) _ _ : Result Rows) = done
  have ok : ∃ out, done = .ok out := by
    rw [←eq]
    apply traverseList
    intro _ _ s
    simp only [pure_bind]
    repeat' first | exact ⟨_,rfl⟩ | split
  obtain ⟨_,rfl⟩ := ok
  rfl

theorem runsBank (seen : Matches rs args row a.frame.slots) (size : Aligned a) (valid : BankOperands row op) :
    (Scheduler.runBank cfg a w op y n).isOk := by
  cases op with
  | cleanup => exact cleanup
  | save bank arg =>
    have bound := physical_bound seen size valid.1
    obtain ⟨_,read⟩ := word seen size valid.2
    simp only [Scheduler.runBank,IR.BankOp.model,System.exec,getElem?_pos (physical a.frame.slots a.banks) bank bound,read,bind,Option.bind,Option.pure_def]
    rfl
  | restore dst bank =>
    let rows := physical a.frame.slots a.banks
    have b := physical_bound seen size valid.2
    have d := physical_bound seen size valid.1
    simp only [Scheduler.runBank,IR.BankOp.model,System.exec,getElem?_pos (physical a.frame.slots a.banks) bank b,bind,Option.bind]
    cases h : (physical a.frame.slots a.banks)[bank].restore? with
    | none => rfl
    | some pair =>
      obtain ⟨value,updated⟩ := pair
      have stored := put (x := value) (s := rows.set bank updated) (dst := dst) (by simpa [rows] using d)
      dsimp only [rows] at stored
      simp only [Option.pure_def,if_true,stored]
      rfl
  | views i body =>
    obtain ⟨token,cells,r,epoch,slot,idx,owned⟩ := owner seen size valid
    simp [Scheduler.runBank,IR.BankOp.model,System.exec,idx,owned,System.Val.kind]
    cases performed : System.runView? body r cfg.branch with
    | none => rfl
    | some updated =>
      obtain ⟨_,_,_,_,value,_⟩ := System.runView_owner performed
      simp only [if_true,slot,install idx,value]
      rfl
  | copy d off s start count =>
    obtain ⟨_,_,dst,_,slot,idx,held⟩ := owner seen size valid.1
    obtain ⟨_,_,src,_,_,j,other⟩ := owner seen size valid.2.1
    obtain ⟨di,dx⟩ := word seen size valid.2.2.1
    obtain ⟨si,sx⟩ := word seen size valid.2.2.2.1
    obtain ⟨k,len⟩ := word seen size valid.2.2.2.2
    simp [Scheduler.runBank,IR.BankOp.model,System.exec,idx,j,dx,sx,len,held,other,System.Val.kind]
    cases performed : dst.copy? src di.toNat si.toNat k.toNat with
    | none => rfl
    | some updated =>
      obtain ⟨_,_,_,_,value⟩ := System.copy_owner performed
      simp only [if_true,slot,install idx,value]
      rfl

end Vive.Core.Reference.Interleaving.Runnable
