-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Port

/-! Each successful lock or unlock in a scheduled call tree
    contributes one transfer of the exact descriptor payload.
    The corresponding handle is returned in the public frame. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled

open Interleaving.CallTree (Eval Observe Selection)
open Interleaving.Hosted (Driver)
open Dialogue (Exchange)
variable {d : Driver σ}

open SharedCell (handle guardValue acquired restored)
open SharedCell.Edit (Endpoint)
variable {id : UInt64}

abbrev take_ := SharedCell.Operation.lock true

def Loaded (d : Driver σ) (id : UInt64) (v : Value) :=
  ∃ m h out k, oracle d (.external take_.symbol) (take_.raw id (.word 0) false) m h out k ∧
    out.ok ∧ take_.receive (.word 0) out = v

theorem lock (f : Endpoint p dst take_) (r : Selection p f.name)
    (answers : take_.answers (oracle d) id (.word 0))
    (actual : run d p policy f.proc #[some (handle id),none,none] log tag slots) :
    ∃ v, Loaded d id v ∧ tag = true ∧ Prefix (acquired id v) slots ∧ log = [.acquired id v] := by
  obtain ⟨m,h,out,k,issued,rfl,retry,reply⟩ := shared f r answers actual
  have ok := retry rfl
  let v := take_.receive (.word 0) out
  rw [ok,←f.binding.body.arity true] at reply
  obtain ⟨yes,ret⟩ := visible_prefix (expected := acquired id v) reply
  refine ⟨v,⟨_,_,_,_,issued,ok,rfl⟩,yes,ret,?_⟩
  have content : out.slots[2]! = some (SharedCell.full v) := by
    have slots_ : out.slots = take_.raw id v out.ok := answers _ _ _ _ issued
    rw [slots_,ok]; rfl
  change (if out.ok then [takeMark id out.slots[2]!] else []) = _
  rw [ok,content]; rfl

theorem unlock (f : Endpoint p dst .unlock) (r : Selection p f.name)
    (answers : SharedCell.Operation.unlock.answers (oracle d) id v)
    (actual : run d p policy f.proc #[some (guardValue id),some v,none] log tag slots) :
    tag = true ∧ Prefix (restored id) slots ∧ log = [.returned id v] := by
  obtain ⟨m,h,out,k,issued,rfl,retry,reply⟩ := shared f r answers actual
  have ok := retry rfl
  rw [ok,←f.binding.body.arity true] at reply
  obtain ⟨yes,ret⟩ := visible_prefix (expected := restored id) reply
  refine ⟨yes,ret,?_⟩
  unfold received
  rw [ok]; rfl

theorem retained (f : Endpoint p dst .retain) (r : Selection p f.name)
    (answers : SharedCell.Operation.retain.answers (oracle d) id (.word 0))
    (actual : run d p policy f.proc #[some (handle id),none] log tag slots) :
    tag = true ∧ Prefix (duplicate (some (handle id))) slots ∧ log = [.retain id] := by
  obtain ⟨_,_,out,_,_,rfl,_,reply⟩ := shared f r answers actual
  rw [←f.binding.body.arity out.ok] at reply
  obtain ⟨yes,ret⟩ := visible_prefix (expected := duplicate (some (handle id))) reply
  exact ⟨yes,ret,rfl⟩

theorem released (f : Endpoint p dst .release) (r : Selection p f.name)
    (answers : SharedCell.Operation.release.answers (oracle d) id (.word 0))
    (actual : run d p policy f.proc #[some (handle id)] log tag slots) :
    tag = true ∧ Prefix gone slots ∧ log = [.release id] := by
  obtain ⟨_,_,out,_,_,rfl,_,reply⟩ := shared f r answers actual
  rw [←f.binding.body.arity out.ok] at reply
  obtain ⟨yes,ret⟩ := visible_prefix (expected := gone) reply
  exact ⟨yes,ret,rfl⟩

end Vive.Core.Reference.Library.TaskGroup.Scheduled
