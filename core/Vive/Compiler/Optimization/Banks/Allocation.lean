-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Saved

/-! Denial uses the same physical bank and next epoch in both
activations. After an allocation, the slot determines whether the
scheduler issues a new identity in the common allocation log. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
open Interleaving (hit)
variable {p q : Checked} {a b : CheckedProc} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {s : Slots} {w : World}
variable {pc i j y n k d : Nat} {held : Standard.Local} {ls rs : Rows} {flag : Bool} {x : Arg}
variable {full : Mask}
private instance : Inhabited System.Row := ⟨System.Row.empty 0⟩

def denied (cfg : Runtime.Service.RunOptions) (k : Identity) :=
  !cfg.allocation || cfg.deny == some (k.bank,k.next) || decide (k.next ≥ 2^64-1)

def issued (rows : Rows) (i : Nat) :=
  let b := rows[i]!
  rows.set! i {b with next := b.next+1,val := .owner b.next #[]}

def ticket (w : World) (id : Nat) (k : Identity) :=
  {w with allocations := w.allocations.insert id (k.bank,k.next)}

def issue (rows : Rows) (d : Nat) (w : World) (s : Slots) : Rows × World :=
  match s[d]! with
  | some (.owner id _) => (issued rows d,ticket w id (key rows[d]!))
  | _ => (rows,w)

@[simp] theorem issued_size : (issued ls d).size = ls.size := by simp [issued]

private theorem read_key (h : keys ls = keys rs) : key ls[d]! = key rs[d]! := by
  have check := congrArg (fun rows : List Identity => rows[d]?) h
  simp only [keys,List.getElem?_map,Array.getElem?_toList] at check
  cases l : ls[d]? <;> cases r : rs[d]? <;> simp [l,r] at check
  all_goals simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,l,r,check]

private def bump (id : Identity) := {id with next := id.next+1}

private theorem bumped : keys (issued ls d) = (keys ls).set d (bump (key ls[d]!)) := by
  rw [issued,keys_set]
  rfl

private theorem saved_stacks (before : Empty (keys ls) full) : Empty (keys (issued ls d)) full := by
  rw [bumped]
  intro i r absent hit
  by_cases eq : d = i
  · subst i
    have size := (List.getElem?_eq_some_iff.mp hit).1
    have inside : d < ls.size := by simpa using size
    rw [List.getElem?_set_self (by simpa using inside)] at hit
    cases hit
    change (key ls[d]!).saved = []
    apply before _ _ absent
    simp [keys,getElem!_pos ls d inside,inside]
  · rw [List.getElem?_set_ne eq] at hit
    exact before _ _ absent hit

theorem alloc_tick (site : a.code[pc]? = some (.step (.alloc d x) y n)) :
    tick p cfg policy i (state a pc s held ls w) =
      if denied cfg (key ls[d]!) then state a n s held ls w
      else (runOp policy s w.memory (.alloc d x)).toOption.bind fun e =>
        let (rows,after) := issue ls d {w with memory := e.mem} e.slots
        state a (if e.ok then y else n) e.slots held rows after := by
  rw [active_tick]
  simp only [atFrame,Scheduler.active,hit site,Scheduler.advanceFrame,Machine.advance,site,
    allocation?,Bool.true_and,denied,key]
  split
  · rfl
  · cases run : runOp policy s w.memory (.alloc d x) with
    | error msg => simp [run,pure,Except.pure,Except.toOption,bind,Except.bind]
    | ok e =>
      simp [run,issued,issue,state,atFrame,ticket,key,bind,Except.bind,pure,Except.pure,Except.toOption]
      cases e.slots[d]! with
      | none => rfl
      | some v => cases v <;> rfl

theorem allocate (h : Match policy a b pc full s ls rs) (before : a.code[pc]? = some (.step (.alloc d x) y n))
    (after : b.code[pc]? = some (.step (.alloc d x) y n)) : Move p q cfg policy i j a b pc s held ls rs w := by
  have eq := read_key (d := d) h.same
  left
  rw [alloc_tick before,alloc_tick after,eq]
  split
  · exact .next (h.keep (h.seen.next after (.tail _ (.head _))) rfl (.denied after (.alloc ..)) rfl rfl)
  cases run : runOp policy s w.memory (.alloc d x) with
  | error _ => exact .error
  | ok e =>
    have seen := h.seen.next after (runOp_successor run)
    have size := run_size run
    simp only [Except.toOption,Option.bind,issue]
    cases e.slots[d]! with
    | none => exact .next (h.keep seen size (.op after run) rfl rfl)
    | some v =>
      cases v <;> try exact .next (h.keep seen size (.op after run) rfl rfl)
      rw [eq]
      apply Related.next
      refine ⟨seen,size.trans h.width,by rw [size,h.banks,issued_size],?_,saved_stacks h.fresh,h.history.step (.op after run)⟩
      rw [bumped,bumped,eq,h.same]

end Vive.Compiler.Optimization.Banks
