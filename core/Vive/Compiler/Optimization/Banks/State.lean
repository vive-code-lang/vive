-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Clock
import Vive.Compiler.Optimization.Banks.Masks
import Vive.Compiler.Optimization.Banks.Plan
import Vive.Compiler.Optimization.Banks.Operations

/-! The scheduler agrees on every live slot and on the bank identities,
allocation epochs and saved words. At return both reports derive the
same receipts from the common memory and allocation log. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
variable {a b : CheckedProc} {s t : Slots} {left right : Rows} {pc : Nat}

/-- The stored continuations surrounding one activation. Local
instructions leave both stacks in place. -/
structure Context where
  proc : CheckedProc
  stack : List Machine.Continuation := []
  saved : List Scheduler.Saved := []

def Context.root (q : CheckedProc) : Context := {proc := q}
instance : Coe CheckedProc Context := ⟨Context.root⟩

@[simp] theorem Context.proc_root (q : CheckedProc) : (Context.root q).proc = q := rfl

def atFrame (q : Context) (pc : Nat) (s : Slots) (held : Standard.Local) (rows : Rows) : Activation :=
  {frame := ⟨q.proc,pc,s⟩,held,banks := rows,stack := q.stack,saved := q.saved}

abbrev state (q : Context) (pc : Nat) (s : Slots) (held : Standard.Local) (rows : Rows) (w : World) : Process :=
  some (.active (atFrame q pc s held rows),w)

def result (out : Scheduler.Outcome) :=
  (out.stop,out.memory,out.held,out.protocols,out.banks.toList.map (fun r => (key r,r.receipts)))

private theorem receipts (eq : keys ls = keys rs) :
    result (report answer held ls w) = result (report answer held rs w) := by
  unfold result report
  dsimp only
  generalize (Array.foldl _ _ w.memory.released : Std.HashMap Nat (List Nat)) = history
  have same := congrArg (List.map (fun k : Identity => (k,history[k.bank]?.getD []))) eq
  simpa [keys,List.map_map,Function.comp_def,key] using same

def Past (policy : RunPolicy) (b : CheckedProc) (pc : Nat) (s : Slots) :=
  ∃ input, input.size = b.decl.slots.length ∧ Analysis.Visit (RawStep b policy) input pc s

theorem Past.words (trace : Past policy b pc s) : Correspondence.Frame.Homes.Holds (aliases b pc) s := by
  obtain ⟨_,width,path⟩ := trace
  exact Correspondence.Frame.Homes.knowledge width path

theorem Past.step (trace : Past policy b pc s) (raw : RawStep b policy pc s next t) : Past policy b next t := by
  obtain ⟨_,width,path⟩ := trace
  exact ⟨_,width,.next path raw⟩

structure Match (policy : RunPolicy) (a b : CheckedProc) (pc : Nat) (full : Mask) (s : Slots) (left right : Rows) : Prop where
  seen : Visits b pc full
  width : s.size = a.decl.slots.length
  banks : s.size = left.size
  same : keys left = keys right
  fresh : Empty (keys left) full
  history : Past policy b pc s

namespace Match
variable (h : Match policy a b pc full s left right)
include h

theorem size : s.size = right.size := h.banks.trans (keys_size h.same)
theorem bank {k : Nat} (inside : k < a.decl.slots.length) : k < left.size := by rw [←h.banks,h.width]; exact inside
theorem other {k : Nat} (inside : k < a.decl.slots.length) : k < right.size := by rw [←h.size,h.width]; exact inside

theorem index {k : Nat} (inside : k < a.decl.slots.length) : ∃ v, (keys left)[k]? = some v := by
  have at_ : k < (keys left).length := by simpa using h.bank inside
  exact ⟨_,getElem?_pos (keys left) k at_⟩

theorem keep (next : Visits b dst full) (width : t.size = s.size)
    (event : RawStep b policy pc s dst t)
    (source : keys newLeft = keys left) (target : keys newRight = keys right) :
    Match policy a b dst full t newLeft newRight :=
  ⟨next,width.trans h.width,(width.trans h.banks).trans (keys_size source).symm,
    source.trans (h.same.trans target.symm),source.symm ▸ h.fresh,h.history.step event⟩

end Match

inductive Related (policy : RunPolicy) (a b : Context) : Process → Process → Prop where
  | error : Related policy a b none none
  | next {pc : Nat} {s : Slots} (live : Match policy a.proc b.proc pc full s l r) : Related policy a b (state a pc s h l w) (state b pc s h r w)
  | done (banks : keys l = keys r) : Related policy a b (some (.returned out h l,w)) (some (.returned out h r,w))

abbrev Relation (policy : RunPolicy) (a b : Context) : Rel := fun _ _ => Related policy a b

theorem Related.result {a b : Context} (rel : Related policy a b before after) : observe result before = observe result after := by
  cases rel with
  | error | next => rfl
  | done eq => exact congrArg some (receipts eq)

private theorem fresh {args : Slots} (q : CheckedProc) :
    Empty (keys (privateBanks w (System.initial args.size).toArray q.decl.locals.length).1) [] := by
  intro i k _ at_
  simp [keys,privateBanks,System.initial,List.getElem?_map] at at_
  rcases List.mem_append.mp (List.mem_of_getElem? at_) with h|h <;>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h <;> rfl

theorem start (ok : Body a b scope) (arity : args.size = a.decl.args.length) :
    Related policy a b (some (boot a args grants memory id_)) (some (boot b args grants memory id_)) := by
  have count : a.decl.locals.length = b.decl.locals.length := by
    simpa using congrArg Array.size ok.layout.2.2.2.2
  simp only [boot,Machine.frame,←count,←Correspondence.Link.entrySlots_eq ok.layout]
  apply Related.next (full := [])
  have width : (entrySlots a args).size = b.decl.slots.length := by
    simp [entrySlots,Proc.slots,arity,count,ok.layout.1]
  refine ⟨.entry,by simp [entrySlots,Proc.slots,arity],?_,rfl,fresh a,_,width,.entry⟩
  simp [entrySlots,privateBanks,System.initial]

end Vive.Compiler.Optimization.Banks
