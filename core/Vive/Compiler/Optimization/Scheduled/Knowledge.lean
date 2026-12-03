-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Reader
import Vive.Compiler.Optimization.Observations

/-! Reconstruct the original aliases, cell observations and available
words at every local site of a scheduled run. A call preserves positions
outside its actuals, independently of the values it returns. -/
namespace Vive.Compiler.Optimization.Scheduled
open Core Reference
variable {p : Checked} {q : CheckedProc} {policy : RunPolicy} {s t : Slots} {pc : Nat}

def readings (p : Checked) (q : CheckedProc) : Sites := observedAt p.records q (Tags.seed p q)

def Prior (p : Checked) (policy : RunPolicy) (q : CheckedProc) (pc : Nat) (slots : Slots) :=
  ∃ s, s.size = q.decl.slots.length ∧ Tags.Held (Tags.seed p q) s ∧ Analysis.Visit (RawStep q policy) s pc slots

theorem Prior.begin_ (width : args.size = q.decl.args.length) (tags : Tags.Held (Tags.seed p q) (entrySlots q args)) :
    Prior p policy q 0 (entrySlots q args) :=
  ⟨_,by simp [entrySlots,Proc.slots,width],tags,.entry⟩

theorem Prior.next (h : Prior p policy q pc s) (act : RawStep q policy pc s dst t) :
    Prior p policy q dst t := by
  obtain ⟨_,size,init,path⟩ := h
  exact ⟨_,size,init,.next path act⟩

theorem Prior.width (h : Prior p policy q pc s) : s.size = q.decl.slots.length := by
  obtain ⟨_,size,_,path⟩ := h
  exact (RawStep.size path).trans size

theorem Prior.holds (h : Prior p policy q pc s) : Optimization.Holds (readings p q pc) s := by
  obtain ⟨_,arity,init,path⟩ := h
  exact observations path arity init (by simp [Correspondence.Frame.Homes.Holds])

theorem Prior.scheduled (h : Prior p policy q pc s) (site : q.code[pc]? = some (.step op y n))
    (ok : Provider.Observed q.decl op s exit t) : Prior p policy q (if exit then y else n) t :=
  h.next (.scheduled site ok)

theorem Prior.performed (h : Prior p policy q pc s) (site : q.code[pc]? = some i)
    (ran : perform i policy s mem = .ok out) : Prior p policy q out.pc out.slots := by
  cases i with
  | jump dst => cases ran; exact h.next (.jump site)
  | fault | ret _ => cases ran
  | step op y n =>
    cases raw : runOp policy s mem op <;> simp only [perform,raw,Except.map] at ran <;> cases ran
    exact h.next (.op site raw)

theorem Prior.resumed {ok : Bool} (h : Prior p policy q pc s) (site : q.code[pc]? = some (.step (.call name ts xs []) y n)) :
    Prior p policy q (if ok then y else n) (restoreArgs (moveArgs s xs) xs t) :=
  h.next (.call site ok t)

end Vive.Compiler.Optimization.Scheduled
