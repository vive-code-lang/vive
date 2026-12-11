-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Alignment.Refusal
import Vive.Compiler.Correspondence.Calculations

namespace Vive.Compiler.Correspondence.Frame
open Core Reference Order
variable {read : Fetch}


private theorem Span.leading (x : Span read u (k+1) i t shape body) :
    ∃ op n t' shape' body', read i = some (.step op (i+1) n) ∧
      Span read u k (i+1) t' shape' body' := by
  cases x <;> rename_i tail
  all_goals exact ⟨_,_,_,_,_,by assumption,tail⟩

private theorem Span.stop (x : Span read u k i t shape body) : i+k = u.stop := by
  induction x <;> omega

/-- Enter at the first primitive of a word expression, after any frame
    movement on its incoming edge. No rearrangement is permitted inside. -/
def Began (script : Script) (q : CheckedProc) (pc : Nat) :=
  ∃ op y n, q.code[pc]? = some (.step op y n) ∧ transfer script op = false

private theorem primitive (valid : Valid script q) (member : u ∈ script.script.calculations)
    (active : u.start < i ∨ Began script.script q pc) (later : i < u.stop)
    (site : Reached script q i pc) (held : Homes.Holds (Homes.known q pc) slots)
    (a : script.read i = some (.step source y n)) (b : q.code[pc]? = some (.step op l r))
    (ran : runOp policy slots m op = .ok e) :
    runOp policy slots m source = .ok e ∧
      Reached script q (if e.ok then y else n) (if e.ok then l else r) := by
  obtain ⟨_,rel,forward⟩ := valid _ _ site
  cases rel with
  | halt _ found | fault _ found | jump _ found | insertedJump found => simp [b] at found
  | action left right same _ =>
    simp only [a,b,Option.some.injEq,IR.Instruction.step.injEq] at left right
    obtain ⟨rfl,rfl,rfl⟩ := left
    obtain ⟨rfl,rfl,rfl⟩ := right
    have next := forward _ (path_mem (Alignment.refused ran))
    refine ⟨Homes.same_effect same held ran,?_⟩
    cases bit : e.ok <;> simpa [bit] using next
  | rearrange right allowed =>
    rcases active with inside|⟨_,_,_,entry,first⟩
    · have := allowed.2 _ member
      omega
    · rw [entry] at right
      obtain ⟨rfl,_,_⟩ := IR.Instruction.step.inj (Option.some.inj right)
      simp [Order.allowed,first] at allowed

/-- An interval of the concrete checked graph. Count primitive steps,
    skipping unconditional jumps and stopping at the first failed guard. -/
inductive Steps (q : CheckedProc) (policy : RunPolicy) :
    Nat → Nat → Slots → Memory → Bool → Nat → Slots → Memory → Prop where
  | done : Steps q policy 0 pc slots m true pc slots m
  | jump (hit : q.code[pc]? = some (.jump dst))
      (tail : Steps q policy (k+1) dst slots m ok end_ out final) :
      Steps q policy (k+1) pc slots m ok end_ out final
  | yes (hit : q.code[pc]? = some (.step op l r)) (ran : runOp policy slots m op = .ok e)
      (passed : e.ok = true) (tail : Steps q policy k l e.slots e.mem ok end_ out final) :
      Steps q policy (k+1) pc slots m ok end_ out final
  | no (hit : q.code[pc]? = some (.step op l r)) (ran : runOp policy slots m op = .ok e)
      (failed : e.ok = false) : Steps q policy (k+1) pc slots m false r e.slots e.mem

theorem Steps.project (valid : Valid script q) (member : u ∈ script.script.calculations)
    (arity : initial.size = q.decl.slots.length) (path : Analysis.Visit (RawStep q policy) initial pc slots)
    (site : Reached script q i pc) (span : Span script.read u k i t shape body)
    (begin_ : u.start ≤ i) (active : u.start < i ∨ Began script.script q pc)
    (steps : Steps q policy k pc slots m ok end_ out final) :
    ∃ j, Reached script q j end_ ∧ Attempt script.read policy k i slots m ok j out final := by
  induction steps generalizing i t shape body with
  | done => exact ⟨i,site,rfl,rfl,rfl,rfl⟩
  | jump hit _ ih =>
    obtain ⟨_,_,_,_,_,here,_⟩ := span.leading
    have inside : u.start < i := by
      rcases active with inside|⟨_,_,_,start,_⟩
      · exact inside
      · simp [hit] at start
    obtain ⟨_,rel,edges⟩ := valid _ _ site
    cases rel with
    | halt a _ | fault a _ | jump a _ => simp [here] at a
    | action _ b _ _ | rearrange b _ => simp [hit] at b
    | insertedJump b =>
      simp only [hit,Option.some.injEq,IR.Instruction.jump.injEq] at b
      cases b
      exact ih (.next path (.jump hit)) (edges _ (List.mem_cons_self ..)) span begin_ (.inl inside)
  | yes hit ran pass _ ih =>
    obtain ⟨_,_,_,_,_,here,tail⟩ := span.leading
    have finish := span.stop
    obtain ⟨equiv,next⟩ := primitive valid member active (by omega) site (Homes.knowledge arity path) here hit ran
    have visit := Analysis.Visit.next path (RawStep.op hit ran)
    simp [pass] at visit next
    obtain ⟨j,exit,rest⟩ := ih visit next tail (by omega) (.inl (by omega))
    exact ⟨j,exit,_,_,_,_,here,equiv,by simpa [pass] using rest⟩
  | no hit ran fail =>
    obtain ⟨_,_,_,_,_,here,_⟩ := span.leading
    have finish := span.stop
    obtain ⟨equiv,next⟩ := primitive valid member active (by omega) site (Homes.knowledge arity path) here hit ran
    simp [fail] at next
    exact ⟨_,next,_,_,_,_,here,equiv,by simp [fail]⟩

end Vive.Compiler.Correspondence.Frame
