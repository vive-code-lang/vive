-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Clock
import Vive.Compiler.Optimization.Banks.Plan
import Vive.Compiler.Optimization.Banks.Operations

/-! The scheduler agrees on every live slot and on the bank identities,
allocation epochs and saved words. At return both reports derive the
same receipts from the common memory and allocation log. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
variable {a b : CheckedProc} {s t : Slots} {left right : Rows} {pc : Nat}

def atFrame (q : CheckedProc) (pc : Nat) (s : Slots) (held : Standard.Local) (rows : Rows) : Activation :=
  {frame := ⟨q,pc,s⟩,held,banks := rows}

abbrev state (q : CheckedProc) (pc : Nat) (s : Slots) (held : Standard.Local) (rows : Rows) (w : World) : Process :=
  some (.active (atFrame q pc s held rows),w)

def Empty (ks : List Identity) := ∀ (i : Nat) (k : Identity), ks[i]? = some k → k.saved = []

def result (out : Scheduler.Outcome) :=
  (out.stop,out.memory,out.held,out.protocols,out.banks.toList.map (fun r => (key r,r.receipts)))

private theorem receipts (eq : keys ls = keys rs) :
    result (report answer held ls w) = result (report answer held rs w) := by
  unfold result report
  dsimp only
  generalize (Array.foldl _ _ w.memory.released : Std.HashMap Nat (List Nat)) = history
  have same := congrArg (List.map (fun k : Identity => (k,history[k.bank]?.getD []))) eq
  simpa [keys,List.map_map,Function.comp_def,key] using same

structure Match (a b : CheckedProc) (pc : Nat) (full : Bool) (s : Slots) (left right : Rows) : Prop where
  seen : Visits b pc full
  width : s.size = a.decl.slots.length
  banks : s.size = left.size
  same : keys left = keys right
  fresh : full = false → Empty (keys left)

namespace Match
variable (h : Match a b pc full s left right)
include h

theorem size : s.size = right.size := h.banks.trans (keys_size h.same)
theorem bank {k : Nat} (inside : k < a.decl.slots.length) : k < left.size := by rw [←h.banks,h.width]; exact inside
theorem other {k : Nat} (inside : k < a.decl.slots.length) : k < right.size := by rw [←h.size,h.width]; exact inside

theorem index {k : Nat} (inside : k < a.decl.slots.length) : ∃ v, (keys left)[k]? = some v := by
  have at_ : k < (keys left).length := by simpa using h.bank inside
  exact ⟨_,getElem?_pos (keys left) k at_⟩

theorem keep (next : Visits b dst full) (width : t.size = s.size)
    (source : keys newLeft = keys left) (target : keys newRight = keys right) :
    Match a b dst full t newLeft newRight :=
  ⟨next,width.trans h.width,(width.trans h.banks).trans (keys_size source).symm,
    source.trans (h.same.trans target.symm),fun proof => source.symm ▸ h.fresh proof⟩

end Match

inductive Related (a b : CheckedProc) : Process → Process → Prop where
  | error : Related a b none none
  | next {pc : Nat} {s : Slots} (live : Match a b pc full s l r) : Related a b (state a pc s h l w) (state b pc s h r w)
  | done (banks : keys l = keys r) : Related a b (some (.returned out h l,w)) (some (.returned out h r,w))

abbrev Relation (a b : CheckedProc) : Rel := fun _ _ => Related a b

theorem Related.result (rel : Related a b before after) : observe result before = observe result after := by
  cases rel with
  | error | next => rfl
  | done eq => exact congrArg some (receipts eq)

private theorem fresh {args : Slots} (q : CheckedProc) :
    Empty (keys (privateBanks w (System.initial args.size).toArray q.decl.locals.length).1) := by
  intro i k at_
  simp [keys,privateBanks,System.initial,List.getElem?_map] at at_
  rcases List.mem_append.mp (List.mem_of_getElem? at_) with h|h <;>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h <;> rfl

theorem start (ok : Body a b) (arity : args.size = a.decl.args.length) :
    Related a b (some (boot a args grants memory id_)) (some (boot b args grants memory id_)) := by
  have count : a.decl.locals.length = b.decl.locals.length := by
    simpa using congrArg Array.size ok.layout.2.2.2.2
  simp only [boot,Machine.frame,←count,←Correspondence.Link.entrySlots_eq ok.layout]
  apply Related.next (full := false)
  refine ⟨.entry,by simp [entrySlots,Proc.slots,arity],?_,rfl,fun _ => fresh a⟩
  simp [entrySlots,privateBanks,System.initial]

end Vive.Compiler.Optimization.Banks
