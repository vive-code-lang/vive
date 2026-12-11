-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Saved

/-! Denial uses the same physical bank and next epoch in both
activations. After an allocation, the slot determines whether the
scheduler issues a new identity in the common allocation log. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
open Interleaving (hit)
variable {p q : Checked} {a b : Context} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {s : Slots} {w : World}
variable {pc i j y n k d : Nat} {held : Standard.Local} {ls rs : Rows} {flag : Bool} {x : Arg}
variable {full : Mask}

def denied (cfg : Runtime.Service.RunOptions) (k : Identity) (fresh := true) :=
  Scheduler.deniesAllocation cfg k.bank k.next fresh

def issued (rows : Rows) (i : Nat) :=
  rows.set! i (Scheduler.issuedRow rows[i]!)

def ticket (w : World) (id : Nat) (k : Identity) :=
  {w with allocations := w.allocations.insert id (k.bank,k.next)}

def issue (rows : Rows) (d : Nat) (w : World) (s : Slots) : Rows × World :=
  let receipt := Scheduler.issueOwner rows d w.allocations s[d]!
  (receipt.1,{w with allocations := receipt.2})

@[simp] theorem issued_size : (issued ls d).size = ls.size := by simp [issued]

private def bump (id : Identity) := {id with next := id.next+1}

private theorem bumped : keys (issued ls d) = (keys ls).set d (bump (key ls[d]!)) := by
  rw [issued,keys_set]
  rfl

theorem issue_eq (matches_ : keys ls = keys rs) (h : s[d]! = (t : Slots)[d]!) :
    keys (issue ls d w s).1 = keys (issue rs d w t).1 ∧ (issue ls d w s).2 = (issue rs d w t).2 := by
  unfold issue Scheduler.issueOwner
  dsimp only
  rw [h]
  split
  · change keys (issued ls d) = keys (issued rs d) ∧
      ticket w _ (key ls[d]!) = ticket w _ (key rs[d]!)
    simp only [bumped,matches_,read_key matches_,and_self]
  · exact ⟨matches_,rfl⟩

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

inductive Allocates (proc : Proc) : Op → Nat → Bool → Prop where
  | alloc : Allocates proc (.alloc dest count) dest true
  | words : Allocates proc (.fromWords dest xs) dest true
  | reserve (ok : proc.slots[dest]!.ty == Ty.owner) : Allocates proc (.reserve dest count) dest false

theorem alloc_tick (site : a.proc.code[pc]? = some (.step op y n)) (kind : Allocates a.proc.decl op d fresh) :
    tick p cfg policy i (state a pc s held ls w) =
      if denied cfg (key ls[d]!) fresh then state a n s held ls w
      else (runOp policy s w.memory op).toOption.bind fun e =>
        let world := {w with memory := e.mem}
        let (rows,after) := if fresh then issue ls d world e.slots else (ls,world)
        state a (if e.ok then y else n) e.slots held rows after := by
  rw [active_tick]
  have alloc : allocation? a.proc.decl (.step op y n) = some (d,n,fresh) := by
    cases kind <;> simp only [allocation?, *, ↓reduceIte]
  cases kind <;> simp only [atFrame,Scheduler.active,hit site,Scheduler.advanceFrame,Machine.advance,site,alloc,Scheduler.allocationDenied,denied,key]
  all_goals
    split
    · rfl
    · cases run : runOp policy s w.memory _ with
      | error msg => simp [run,pure,Except.pure,Except.toOption,bind,Except.bind]
      | ok e =>
        simp [run,issue,state,atFrame,bind,Except.bind,pure,Except.pure,Except.toOption]

theorem allocate (h : Match env policy a.proc b.proc pc full s ls rs) (before : a.proc.code[pc]? = some (.step src y n))
    (after : b.proc.code[pc]? = some (.step op y n)) (left_ : Allocates a.proc.decl src d fresh)
    (right_ : Allocates b.proc.decl op d fresh)
    (inputs : runOp policy s w.memory src = runOp policy s w.memory op) : Move env p q cfg policy i j a b pc s held ls rs w := by
  have failed : n ∈ Instr.successors (.step op y n) := by cases right_ <;> exact .tail _ (.head _)
  have local_ : directRoute env (.step op y n) := by cases right_ <;> rfl
  have clean (to_ : Nat) : dirty env b.proc full (.step op y n) to_ = full := by cases right_ <;> rfl
  have may : MayDeny op := by cases right_ <;> constructor
  have eq := read_key (d := d) h.same
  left
  rw [alloc_tick before left_,alloc_tick after right_,eq,inputs]
  split
  · have seen := h.seen.next after failed local_
    rw [clean] at seen
    exact .next (h.keep seen rfl (.denied after may) rfl rfl)
  cases run : runOp policy s w.memory op with
  | error _ => exact .error
  | ok e =>
    have seen := h.seen.next after (runOp_successor run) local_
    rw [clean] at seen
    have size := run_size run
    cases fresh
    · exact .next (h.keep seen size (.op after run) rfl rfl)
    let l := issue ls d {w with memory := e.mem} e.slots
    let r := issue rs d {w with memory := e.mem} e.slots
    have same : keys l.1 = keys r.1 ∧ l.2 = r.2 := issue_eq h.same rfl
    have width : l.1.size = ls.size := Scheduler.issueOwner_size
    have empty : Empty (keys l.1) full := by
      dsimp only [l,issue]
      rcases Scheduler.issueOwner_rows ls d w.allocations e.slots[d]! with made | ⟨unchanged,_⟩
      · rw [made]; exact saved_stacks h.fresh
      · rw [unchanged]; exact h.fresh
    change Related env policy a b (state a _ e.slots held l.1 l.2) (state b _ e.slots held r.1 r.2)
    rw [same.2]
    exact .next ⟨seen,size.trans h.width,by rw [size,h.banks,width],same.1,empty,h.history.step (.op after run)⟩

end Vive.Compiler.Optimization.Banks
