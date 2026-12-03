-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Ops
import Vive.Compiler.Correspondence.Marked.Protocol

/-! Check the protocol against the executable instructions of a selected
procedure. Only the protocol and values identified by concrete call
positions are used as goals. Every branch either follows from an earlier
comparison or has both successors checked. -/

namespace Vive.Compiler.Correspondence.Marked
open Core Reference

private def Valid (q : CheckedProc) (pc index : Nat) (regs : Registers)
    (facts : Facts) (plan : Protocol) : Prop :=
  ∀ {env slots p policy σ} {oracle : Provider.Oracle σ} {m h trace point n k},
    env.calls.drop index = trace → Agrees env regs slots → Holds env facts →
    Observes p policy oracle q pc slots m h trace point n k → Allows env point plan trace

private theorem Valid.reduce (tail : Valid q pc i regs facts (plan.reduce facts)) :
    Valid q pc i regs facts plan := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ tape agree known run
  exact (tail tape agree known run).ofReduce known

private theorem Valid.returns (site : q.code[pc]? = some (.ret ok)) (written : binds regs outputs) :
    Valid q pc i regs facts (.returns ok outputs) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ agree _ run
  cases run <;> simp_all only [Option.some.injEq, reduceCtorEq, IR.Instruction.ret.injEq]
  exact .returns (agree.fits written)

private theorem Valid.jump (site : q.code[pc]? = some (.jump next)) (rest : Valid q next i regs facts plan) :
    Valid q pc i regs facts plan := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ tape agree known run
  cases run <;> simp_all only [Option.some.injEq, reduceCtorEq, IR.Instruction.jump.injEq]
  rename_i _ tail
  exact rest tape agree known tail

private theorem Valid.transfer (site : q.code[pc]? = some (.step op yes no))
    (step : Marked.transfer regs op = some (bit, next))
    (rest : Valid q (if bit then yes else no) i next facts plan) :
    Valid q pc i regs facts plan := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ tape agree known run
  cases run <;> simp_all only [Option.some.injEq, reduceCtorEq, IR.Instruction.step.injEq, false_and]
  case op hit raw tail =>
    obtain ⟨same, transferred⟩ := agree.transfer step raw
    rw [same] at tail
    exact rest tape transferred known tail
  all_goals rw [← site.1] at step; contradiction

private theorem Valid.cmp (site : q.code[pc]? = some (.step (.cmp fn a b) yes no))
    (test : t = Test.mk fn (Registers.read regs a) (Registers.read regs b))
    (next : ∀ bit, (∀ v, t.known facts = some v → bit = v) →
      Valid q (if bit then yes else no) i regs ((t, bit) :: facts) plan) :
    Valid q pc i regs facts plan := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ tape agree known run
  cases run <;> simp_all only [Option.some.injEq, reduceCtorEq, IR.Instruction.step.injEq, false_and]
  case op fetch raw tail =>
    obtain ⟨value, slots⟩ := agree.cmp raw
    rw [slots] at tail
    exact next _ (fun _ h => Option.some.inj (value.symm.trans (Test.known_sound known h)))
      tape agree (known.add value) tail

private theorem tape_next {t : Tape} (cursor : t.calls.drop i = x :: xs) :
    t.calls[i]? = some x ∧ t.calls.drop (i + 1) = xs := by
  constructor
  · have h := congrArg List.head? cursor
    simpa using h
  · have h := congrArg List.tail cursor
    simpa using h

private theorem Valid.call (site : q.code[pc]? = some (.step (.call name types args []) yes no))
    (actuals : binds (Registers.actuals regs args) inputs)
    (rest : ∀ bit, Valid q (if bit then yes else no) (i+1) (regs.resume args i) facts (next bit)) :
    Valid q pc i regs facts (.call name inputs next) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ tape agree known run
  cases run <;> simp_all only [Option.some.injEq, reduceCtorEq, IR.Instruction.step.injEq, Operation.call.injEq]
  case op fetch ran tail => simp [runOp, throw] at ran
  case denied fetch pre tail => simp [prepare_empty] at pre
  case request fetch pre =>
    simp only [prepare_empty, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at pre
    obtain ⟨rfl, rfl⟩ := pre
    exact .request ((agree.actuals args).fits actuals)
  all_goals
    rename_i pre _ tail
    obtain ⟨reply, suffix⟩ := tape_next tape
    simp only [prepare_empty, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at pre
    obtain ⟨rfl, rfl⟩ := pre
    exact .call rfl ((agree.actuals args).fits actuals)
      (rest _ suffix (agree.resume reply args) known tail)

private theorem Valid.free : Valid q pc i regs facts .free := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact .free

private def isFree : Protocol → Bool
  | .free => true
  | _ => false

private theorem Valid.unconstrained (unused : isFree plan) : Valid q pc i regs facts plan := by
  cases plan <;> first | exact Valid.free | contradiction

private def derive (q : CheckedProc) (fuel pc index : Nat) (regs : Registers)
    (facts : Facts) (plan : Protocol) : Result (PLift (Valid q pc index regs facts plan)) := do
  let goal := plan.reduce facts
  if let .unsupported reason := goal then throw reason
  if end_ : isFree goal then
    return ⟨Valid.reduce (Valid.unconstrained end_)⟩
  match fuel with
  | 0 => throw s!"PC {pc}: possible cycle during marked cleanup"
  | depth+1 =>
    let checked ← (show Result (PLift (Valid q pc index regs facts goal)) from match site : q.code[pc]? with
      | some (.ret ok) =>
        match goal with
        | .returns answer expected =>
          if bit : answer = ok then
            if output : binds regs expected then
              pure ⟨by subst answer; exact Valid.returns site output⟩
            else throw s!"PC {pc}: published payload differs from the marked error"
          else throw s!"PC {pc}: expected {if answer then "a normal return" else "a trap"}"
        | _ => throw s!"PC {pc}: return before completing the marked protocol"
      | some (.jump dst) => do
        let valid ← derive q depth dst index regs facts goal
        pure ⟨Valid.jump site valid.down⟩
      | some (.step (.cmp fn a b) yes no) => do
        let t := Test.mk fn (regs.read a) (regs.read b)
        match hit : t.known facts with
        | none => do
          let y ← derive q depth yes index regs ((t, true) :: facts) goal
          let n ← derive q depth no index regs ((t, false) :: facts) goal
          pure ⟨Valid.cmp site (t := t) rfl (fun bit _ => by
            cases bit
            · exact n.down
            · exact y.down)⟩
        | some b => do
          let tail ← derive q depth (if b then yes else no) index regs ((t, b) :: facts) goal
          pure ⟨Valid.cmp site (t := t) rfl (fun _ matched => by rw [matched _ hit]; exact tail.down)⟩
      | some (.step (.call name _ args []) yes no) =>
        match goal with
        | .call expected inputs next => do
          if target : expected = name then
            if owned : binds (regs.actuals args) inputs then
              let regs := regs.resume args index
              let y ← derive q depth yes (index+1) regs facts (next true)
              let n ← derive q depth no (index+1) regs facts (next false)
              pure ⟨by
                subst expected
                apply Valid.call site owned
                intro bit
                cases bit
                · exact n.down
                · exact y.down⟩
            else throw s!"PC {pc}: '{name}' receives a different value"
          else throw s!"PC {pc}: expected '{expected}', reached '{name}'"
        | _ => throw s!"PC {pc}: unexpected call '{name}'"
      | some (.step op yes no) =>
        match move : transfer regs op with
        | some (bit, after) => do
          let tail ← derive q depth (if bit then yes else no) index after facts goal
          pure ⟨Valid.transfer site move tail.down⟩
        | none => throw s!"PC {pc}: unsupported marked operation {repr op}"
      | _ => throw s!"PC {pc}: missing instruction or Core fault")
    return ⟨Valid.reduce checked.down⟩

structure Validation (q : CheckedProc) (plan : Protocol) : Prop where
  allows : ∀ {args p policy σ} {oracle : Provider.Oracle σ} {m h trace point n k},
    args.size = q.decl.args.length →
    Observes p policy oracle q 0 (entrySlots q args) m h trace point n k →
    Allows ⟨entrySlots q args, trace⟩ point plan trace

theorem Validation.accepts (valid : Validation q plan) (count : args.size = q.decl.args.length)
    (ran : History p policy oracle q 0 (entrySlots q args) m h trace ok out n k) :
    Accepts ⟨entrySlots q args, trace⟩ ok out plan trace :=
  valid.allows count ran

/-- Validate the supplied protocol against the selected frame. The reader
walks at most the number of instructions along an acyclic path. -/
def validate (q : CheckedProc) (plan : Protocol) : Result (PLift (Validation q plan)) := do
  let valid ← derive q q.code.size 0 0 (Registers.start q.decl.slots.length) [] plan
  return ⟨⟨by
    intro args _ _ _ _ _ _ trace _ _ _ count ran
    let env : Tape := ⟨entrySlots q args, trace⟩
    have width : env.initial.size = q.decl.slots.length := by
      simp [env, entrySlots, Proc.slots, count]
    apply valid.down (env := env) rfl _ (by simp [Holds]) ran
    rw [← width]
    exact Agrees.start env⟩⟩

/-- A completed invocation follows the requested call and return protocol
with exactly the arguments and replies of its history. -/
theorem Validation.execution (valid : Validation q plan) (count : args.size = q.decl.args.length)
    (ran : Provider.Execution p policy oracle (Machine.frame q args) [] m h (.returned ok out) n k) :
    ∃ trace, History p policy oracle q 0 (entrySlots q args) m h trace ok out n k ∧
      Accepts ⟨entrySlots q args, trace⟩ ok out plan trace := by
  obtain ⟨trace, seen⟩ := History.ofExecution ran
  exact ⟨trace, seen, valid.accepts count seen⟩

end Vive.Compiler.Correspondence.Marked
