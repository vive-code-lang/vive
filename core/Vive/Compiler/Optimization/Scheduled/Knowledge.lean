-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Reader

/-! Reconstruct the original aliases, cell observations and available
words at every local site of a scheduled run. A call preserves positions
outside its actuals, independently of the values it returns. -/
namespace Vive.Compiler.Optimization.Scheduled
open Core Reference
variable {p : Checked} {q : CheckedProc} {policy : RunPolicy} {s t : Slots} {pc : Nat}

def keep : Thunk CallFrame.Plan := Thunk.pure {}

def readings (p : Checked) (q : CheckedProc) : Sites :=
  (information (Inspect.declarations p) p q keep keep [] .unrestricted).site p.records q.decl

def Prior (p : Checked) (policy : RunPolicy) (q : CheckedProc) (pc : Nat) (slots : Slots) :=
  ∃ s, s.size = q.decl.slots.length ∧ Tags.Held (Tags.seed p q) s ∧ Analysis.Visit (CallFrame.SizedStep keep.get q policy) s pc slots

theorem Prior.begin_ (width : args.size = q.decl.args.length) (tags : Tags.Held (Tags.seed p q) (entrySlots q args)) :
    Prior p policy q 0 (entrySlots q args) :=
  ⟨_,by simp [entrySlots,Proc.slots,width],tags,.entry⟩

theorem Prior.next (h : Prior p policy q pc s) (act : CallFrame.Step keep.get q policy pc s dst t) (width : t.size = s.size) :
    Prior p policy q dst t := by
  obtain ⟨_,size,init,path⟩ := h
  exact ⟨_,size,init,.next path ⟨act,width⟩⟩

private theorem width (h : Analysis.Visit (CallFrame.SizedStep plan q policy) s pc t) : t.size = s.size := by
  induction h with
  | entry => rfl
  | next _ φ ih => exact φ.2.trans ih

theorem Prior.width (h : Prior p policy q pc s) : s.size = q.decl.slots.length := by
  obtain ⟨_,size,_,path⟩ := h
  exact (Scheduled.width path).trans size

theorem Prior.holds (h : Prior p policy q pc s) : Optimization.Holds (readings p q pc) s := by
  have size := h.width
  obtain ⟨start,arity,init,path⟩ := h
  have emptyWords : Correspondence.Frame.Homes.Holds [] start := by simp [Correspondence.Frame.Homes.Holds]
  exact ⟨⟨#[],Tags.matched (Tags.tracker.onVisitWith path arity init Tags.joined) size⟩,
    WordFlow.onVisit path arity emptyWords, Loans.onVisit path arity, Cells.onVisit path arity,
    Intervals.onVisit path arity emptyWords⟩

theorem Prior.scheduled (h : Prior p policy q pc s) (site : q.code[pc]? = some (.step op y n))
    (ok : Provider.Observed q.decl op s exit t) : Prior p policy q (if exit then y else n) t :=
  h.next (.scheduled site ok) ok.size

theorem Prior.performed (h : Prior p policy q pc s) (site : q.code[pc]? = some i)
    (ran : perform i policy s mem = .ok out) : Prior p policy q out.pc out.slots := by
  cases i with
  | jump dst => cases ran; exact h.next (.jump site) rfl
  | fault | ret _ => cases ran
  | step op y n =>
    cases raw : runOp policy s mem op <;> simp only [perform,raw,Except.map] at ran <;> cases ran
    exact h.next (.op site raw) (run_size raw)

theorem Prior.resumed {ok : Bool} (h : Prior p policy q pc s) (site : q.code[pc]? = some (.step (.call name ts xs []) y n)) :
    Prior p policy q (if ok then y else n) (restoreArgs (moveArgs s xs) xs t) := by
  apply h.next (.call site ok ?_) (by simp [restoreArgs_size,moveArgs_size])
  intro i keep_
  apply Range.call_other
  intro used
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp used
  have same := List.all_eq_true.mp keep_ (i,j) (List.mem_zipIdx_iff_getElem?.mpr hit)
  simp [keep] at same
  change ({} : CallFrame.Plan).contains (name,j,ok) = true at same
  simp at same

end Vive.Compiler.Optimization.Scheduled
