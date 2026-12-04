-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Shared.Transition
import Vive.Core.Reference.Provider.Shared.Cell
import Vive.Core.Reference.Library.TaskGroup.Scope

/-! Project physical storage onto the bank used by the language's shared-owner proofs. A locked cell's physically retained descriptor is hidden. Creation, lock, unlock and close implement precisely the four transfers in Provider.Shared.takeStep. Counts evolve independently, in natural numbers. -/
namespace Vive.C.Sync.Shared

open Core.Reference.Provider.Shared (Bank Posting install)
open Core.Reference.Library.TaskGroup (Counts writeCount)
open Core.Reference (Value)
open Core (Ty)

abbrev Logical := Core.Reference.Provider.Shared.Cell

def entry (ty : Ty) (view : α → Value) : Option (Cell α) → Logical
  | none => .closed
  | some c => if c.owner = none then .ready ty (view c.payload) else .held ty

def bank (ty : Ty) (view : α → Value) (h : Heap α) : Bank := fun k => entry ty view (h k)
def counted (cell : Option (Cell α)) := (cell.map (·.count.toNat)).getD 0
def shares (h : Heap α) : Counts := fun k => counted (h k)

def posting (ty : Ty) (view : α → Value) : Request α → Reply α → Option Posting
  | .create val ..,.id k => some ⟨k,.create,ty,some (view val),none⟩
  | .lock k ..,.value v => some ⟨k,.acquire,ty,none,some (view v)⟩
  | .unlock k _ v,.ack => some ⟨k,.release,ty,some (view v),none⟩
  | .close k _,.value v => some ⟨k,.close,ty,none,some (view v)⟩
  | _,_ => none

def custody (t : Option Posting) (before after : Bank) : Prop :=
  match t with | some p => p.moves before after | none => after = before

def delta (counts : Counts) : Request α → Reply α → Counts
  | .create ..,.id k => writeCount counts k 1
  | .retain k,_ => writeCount counts k (counts k+1)
  | .release k,_ => writeCount counts k (counts k-1)
  | _,_ => counts

variable {ty : Ty} {view : α → Value} {h : Heap α} {q : Request α} {out : Outcome α}

@[simp] theorem bank_put : bank ty view (put h k v) = install (bank ty view h) k (entry ty view v) := by
  funext j
  by_cases eq : k = j <;> simp [bank,put,install,eq,eq_comm]

theorem bank_count (got : h k = some c) : bank ty view (put h k (some {c with count := n})) = bank ty view h := by
  funext j
  by_cases eq : j = k <;> simp [bank,put,eq,got,entry]

@[simp] theorem shares_put : shares (put h k v) = writeCount (shares h) k (counted v) := by
  funext j
  by_cases eq : k = j <;> simp [shares,put,writeCount,eq,eq_comm]

theorem shares_kept (eq : counted (h k) = counted v) : shares (put h k v) = shares h := by
  funext i
  by_cases hit : i = k <;> simp [shares,put,hit,eq]

open Core.Reference.Provider.Shared (takeStep) in
theorem Transition.custody (step : Transition h q out) (ty : Ty) (view : α → Value) :
    Shared.custody (posting ty view q out.reply) (bank ty view h) (bank ty view out.heap) := by
  cases step <;> try rfl
  case retain got _ | release got _ _ => exact bank_count got
  all_goals
    unfold Shared.custody posting
    simp only [bank_put]
    refine ⟨_,?_,rfl⟩
    simp [takeStep,bank,entry, *]

theorem Transition.counted (step : Transition h q out) : shares out.heap = delta (shares h) q out.reply := by
  cases step <;> try rfl
  case create => simp [delta,Shared.counted]
  case retain got fits => rw [shares_put]; simp only [delta,shares,got,Shared.counted,Option.map,Option.getD,Atomic.inc fits]
  case release got pos _ => rw [shares_put]; simp only [delta,shares,got,Shared.counted,Option.map,Option.getD,Atomic.dec pos]
  all_goals apply shares_kept; simp [Shared.counted, *]

theorem Checked.refines (lib : Checked text) (live : Live h) (ready : Ready h q) (ty : Ty) (view : α → Value) :
    ∃ out, Shared.run text h q = some out ∧ Transition h q out ∧
      custody (posting ty view q out.reply) (bank ty view h) (bank ty view out.heap) ∧
      shares out.heap = delta (shares h) q out.reply ∧ Live out.heap := by
  obtain ⟨out,ran,step,valid⟩ := lib.defined live ready
  exact ⟨out,ran,step,step.custody ty view,step.counted,valid⟩

end Vive.C.Sync.Shared
