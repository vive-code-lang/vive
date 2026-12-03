-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Ops
import Vive.Compiler.Correspondence.Marked.Replies
import Vive.Compiler.Correspondence.Marked.Phase

/-! Check the protocol against the executable instructions of a selected
procedure. Only the protocol and values identified by concrete call
positions are used as goals. Every branch either follows from an earlier
comparison or has both successors checked. -/

namespace Vive.Compiler.Correspondence.Marked
open Core Reference

variable {scope : Scope} {turn : Option Header}

private def Valid (turn : Option Header) (scope : Scope) (q : CheckedProc) (pc index : Nat) (regs : Registers)
    (facts : Facts) (plan : Protocol) : Prop :=
  ∀ {env slots p policy σ} {oracle : Provider.Oracle σ} {m h trace point n k},
    scope.Includes p → env.calls.drop index = trace → Agrees env regs slots → Holds env facts →
    Observes p policy oracle q pc slots m h trace point n k → Passes turn p policy oracle q env point n k plan trace

private theorem Valid.reduce (tail : Valid turn scope q pc i regs facts (plan.reduce facts)) :
    Valid turn scope q pc i regs facts plan := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ admitted tape agree known run
  exact (tail admitted tape agree known run).ofReduce known

private theorem Valid.returns (site : q.code[pc]? = some (.ret ok)) (written : binds regs outputs) :
    Valid turn scope q pc i regs facts (.returns ok outputs) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ admitted _ agree _ run
  cases run <;> simp_all only [Option.some.injEq, reduceCtorEq, IR.Instruction.ret.injEq]
  exact .inl (.returns (agree.fits written))

private theorem Valid.jump (site : q.code[pc]? = some (.jump next)) (rest : Valid turn scope q next i regs facts plan) :
    Valid turn scope q pc i regs facts plan := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ admitted tape agree known run
  cases run <;> simp_all only [Option.some.injEq, reduceCtorEq, IR.Instruction.jump.injEq]
  rename_i _ tail
  exact rest admitted tape agree known tail

private theorem Valid.transfer (site : q.code[pc]? = some (.step op yes no))
    (absent : releaseAt q op = none)
    (step : Marked.transfer regs op = some (bit, next))
    (rest : Valid turn scope q (if bit then yes else no) i next facts plan) :
    Valid turn scope q pc i regs facts plan := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ admitted tape agree known run
  cases run <;> simp_all only [Option.some.injEq, reduceCtorEq, IR.Instruction.step.injEq, false_and]
  case op hit raw tail =>
    obtain ⟨same, transferred⟩ := agree.transfer step raw
    rw [same] at tail
    simp only [releases, absent, Option.map_none, Option.toList_none, List.nil_append] at tape ⊢
    exact rest admitted tape transferred known tail
  all_goals rw [← site.1] at step; contradiction

private theorem noRelease (check : inspect regs op = some pair) : releaseAt q op = none := by
  cases op <;> first | rfl | contradiction

private theorem Valid.branch (site : q.code[pc]? = some (.step op yes no))
    (check : inspect regs op = some (t, updated))
    (next : ∀ bit, (∀ v, t.known facts = some v → bit = v) →
      Valid turn scope q (if bit then yes else no) i (if bit then updated else regs) ((t, bit) :: facts) plan) :
    Valid turn scope q pc i regs facts plan := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ admitted tape agree known run
  cases run <;> simp_all only [Option.some.injEq, reduceCtorEq, IR.Instruction.step.injEq, false_and]
  case op fetch raw tail =>
    simp only [releases, noRelease check, Option.map_none, Option.toList_none, List.nil_append] at tape ⊢
    obtain ⟨value, slots⟩ := agree.inspects check raw
    exact next _ (fun _ h => Option.some.inj (value.symm.trans (Test.known_sound known h)))
      admitted tape slots (known.add value) tail
  case release at_ _ _ => rw [noRelease check] at at_; contradiction
  all_goals rw [← site.1] at check; contradiction

/-- A failed final pattern has an unchanged frame and a self-edge.
Its repeated inspections never reach another request or a return. -/
private theorem noObservation
    (body : Observes p policy oracle q pc s m h trace point n k)
    (site : q.code[pc]? = some (.step op yes pc))
    (check : inspect regs op = some (t, after))
    (agree : Agrees env regs s) (negative : Test.value t env = some false) : False := by
  induction body with
  | op at_ ran tail ih =>
    obtain ⟨rfl,rfl,rfl⟩ := IR.Instruction.step.inj (Option.some.inj (at_.symm.trans site))
    obtain ⟨value, slots⟩ := agree.inspects check ran
    have bit := Option.some.inj (value.symm.trans negative)
    simp only [bit, Bool.false_eq_true, if_false] at slots ih
    exact ih site slots
  | ret | jump => simp_all
  | release at_ mark _ =>
    obtain ⟨rfl,rfl,rfl⟩ := IR.Instruction.step.inj (Option.some.inj (at_.symm.trans site))
    rw [noRelease check] at mark
    contradiction
  | request | denied | call | native =>
    simp_all only [Option.some.injEq, IR.Instruction.step.injEq] <;> first
      | contradiction
      | rw [← site.1] at check; contradiction

private theorem Valid.selfEdge
    (site : q.code[pc]? = some (.step op yes pc)) (check : inspect regs op = some (t, after))
    : Valid turn scope q pc i regs ((t,false)::facts) plan := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ agree known run
  exact (noObservation run site check agree (List.forall_mem_cons.mp known).1).elim

private theorem tape_next {t : Tape} (cursor : t.calls.drop i = x :: xs) :
    t.calls[i]? = some x ∧ t.calls.drop (i + 1) = xs := by
  constructor
  · have h := congrArg List.head? cursor
    simpa using h
  · have h := congrArg List.tail cursor
    simpa using h

private theorem Valid.release (site : q.code[pc]? = some (.step op yes no))
    (recorded : releaseAt q op = some slot)
    (actual : binds (Registers.actuals regs [slot]) inputs)
    (rest : Valid turn scope q yes (i+1) (regs.set! slot .vacant) facts (next true)) :
    Valid turn scope q pc i regs facts (.call .release inputs next) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ admitted tape agree known run
  have eq := releaseAt_drop recorded
  subst op
  cases run <;> simp_all only [Option.some.injEq, reduceCtorEq, IR.Instruction.step.injEq, false_and]
  case release fetch mark live =>
    exact .inl (.request ((agree.actuals [_]).fits actual))
  case op fetch raw tail =>
    obtain ⟨_,_,done⟩ := Result.bind_ok raw
    cases done
    simp only [releases, recorded, Option.map_some, Option.toList_some, List.singleton_append] at tape ⊢
    exact .call rfl ((agree.actuals [slot]).fits actual) (rest admitted (tape_next tape).2 (agree.clear slot) known tail)

private theorem Valid.call (site : q.code[pc]? = some (.step (.call name types args []) yes no))
    (actuals : binds (Registers.actuals regs args) inputs)
    (rest : ∀ bit, scope.possible name bit → Valid turn scope q (if bit then yes else no) (i+1) (regs.resume args i) facts (next bit)) :
    Valid turn scope q pc i regs facts (.call (.procedure name) inputs next) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ admitted tape agree known run
  cases run <;> simp_all only [Option.some.injEq, reduceCtorEq, IR.Instruction.step.injEq, Operation.call.injEq]
  case op fetch ran tail => simp [runOp, throw] at ran
  case release fetch mark live => contradiction
  case denied fetch pre tail => simp [prepare_empty] at pre
  case request fetch pre =>
    simp only [prepare_empty, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at pre
    obtain ⟨rfl, rfl⟩ := pre
    exact .inl (.request ((agree.actuals args).fits actuals))
  all_goals
    rename_i pre _ tail
    obtain ⟨reply, suffix⟩ := tape_next tape
    simp only [prepare_empty, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at pre
    obtain ⟨rfl, rfl⟩ := pre
    exact .call rfl ((agree.actuals args).fits actuals)
      (rest _ (by first | apply Scope.localReply admitted <;> assumption | apply Scope.nativeReply admitted <;> assumption)
        admitted suffix (agree.resume reply args) known tail)

private theorem Valid.free : Valid turn scope q pc i regs facts .free := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ admitted _ _ _ _
  exact .inl .free

private def isFree : Protocol → Bool
  | .free => true
  | _ => false

private theorem Valid.unconstrained (unused : isFree plan) : Valid turn scope q pc i regs facts plan := by
  cases plan <;> first | exact Valid.free | contradiction

private def checkpoint (turn : Option Header) (scope : Scope) (q : CheckedProc) (pc index : Nat)
    (regs : Registers) (facts : Facts) (plan : Protocol) : Option (Result (PLift (Valid turn scope q pc index regs facts plan))) :=
  match turn, plan with
  | some head, .again values =>
    if at_ : head.pc = pc then
      if ready : head.prepared regs values facts q.decl.slots.length then
        some (.ok ⟨by
          intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ agree known run
          rw [← at_] at run
          exact .inr ⟨head,rfl,head.ready ready known agree run⟩⟩)
      else some (.error s!"PC {pc}: loop-carried bindings differ")
    else none
  | _, _ => none

private def derive (turn : Option Header) (scope : Scope) (q : CheckedProc) (fuel pc index : Nat) (regs : Registers)
    (facts : Facts) (plan : Protocol) : Result (PLift (Valid turn scope q pc index regs facts plan)) := do
  let goal := plan.reduce facts
  if let .unsupported reason := goal then throw reason
  if end_ : isFree goal then
    return ⟨Valid.reduce (Valid.unconstrained end_)⟩
  if let some next := checkpoint turn scope q pc index regs facts goal then
    let valid ← next
    return ⟨Valid.reduce valid.down⟩
  match fuel with
  | 0 => throw s!"PC {pc}: possible cycle during marked cleanup"
  | depth+1 =>
    let checked ← (show Result (PLift (Valid turn scope q pc index regs facts goal)) from match site : q.code[pc]? with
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
        let valid ← derive turn scope q depth dst index regs facts goal
        pure ⟨Valid.jump site valid.down⟩
      | some (.step (.call name _ args []) yes no) =>
        match goal with
        | .call expected inputs next => do
          if target : expected = .procedure name then
            if owned : binds (regs.actuals args) inputs then
              let regs := regs.resume args index
              let branch (bit : Bool) : Result (PLift (scope.possible name bit →
                  Valid turn scope q (if bit then yes else no) (index+1) regs facts (next bit))) := do
                if possible : scope.possible name bit then
                  let branch ← derive turn scope q depth (if bit then yes else no) (index+1) regs facts (next bit)
                  pure ⟨fun _ => branch.down⟩
                else pure ⟨fun permits => (possible permits).elim⟩
              let y ← branch true
              let n ← branch false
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
        match hit : releaseAt q op with
        | some slot =>
          match goal with
          | .call .release inputs next =>
            if actual : binds (regs.actuals [slot]) inputs then do
              let rest ← derive turn scope q depth yes (index+1) (regs.set! slot .vacant) facts (next true)
              pure ⟨Valid.release site hit actual rest.down⟩
            else throw s!"PC {pc}: retiring a different nominal value"
          | _ => throw s!"PC {pc}: unexpected release at slot {slot}"
        | none =>
          match checked : inspect regs op with
          | some (t,updated) =>
            let failed (_ : Unit) : Result (PLift (Valid turn scope q no index regs ((t,false)::facts) goal)) :=
              if fixed : no = pc then
                pure ⟨by subst no; exact Valid.selfEdge site checked⟩
              else derive turn scope q depth no index regs ((t,false)::facts) goal
            match hit : t.known facts with
            | none => do
              let y ← derive turn scope q depth yes index updated ((t, true) :: facts) goal
              let n ← failed ()
              pure ⟨Valid.branch site checked (fun bit _ => by
                cases bit
                · exact n.down
                · exact y.down)⟩
            | some false => do
              let n ← failed ()
              pure ⟨Valid.branch site checked (fun _ matched => by rw [matched _ hit]; exact n.down)⟩
            | some true => do
              let y ← derive turn scope q depth yes index updated ((t,true)::facts) goal
              pure ⟨Valid.branch site checked (fun _ matched => by rw [matched _ hit]; exact y.down)⟩
          | none =>
            match move : transfer regs op with
            | some (bit, after) => do
              let tail ← derive turn scope q depth (if bit then yes else no) index after facts goal
              pure ⟨Valid.transfer site hit move tail.down⟩
            | none => throw s!"PC {pc}: unsupported marked operation {repr op}"
      | _ => throw s!"PC {pc}: missing instruction or Core fault")
    return ⟨Valid.reduce checked.down⟩

structure Validation (q : CheckedProc) (plan : Protocol) (scope : Scope := none) : Prop where
  inGraph : ∀ {args p policy σ} {oracle : Provider.Oracle σ} {m h trace point n k},
    scope.Includes p → args.size = q.decl.args.length →
    Observes p policy oracle q 0 (entrySlots q args) m h trace point n k →
    Allows ⟨entrySlots q args, trace⟩ point plan trace

theorem Validation.allows (valid : Validation q plan scope) (count : args.size = q.decl.args.length)
    (ran : Observes p policy oracle q 0 (entrySlots q args) m h trace point n k)
    (included : scope.Includes p := by first | exact Or.inl rfl | exact Or.inr rfl) :
    Allows ⟨entrySlots q args, trace⟩ point plan trace :=
  valid.inGraph included count ran

theorem Validation.accepts (valid : Validation q plan) (count : args.size = q.decl.args.length)
    (ran : History p policy oracle q 0 (entrySlots q args) m h trace ok out n k) :
    Accepts ⟨entrySlots q args, trace⟩ ok out plan trace :=
  valid.allows count ran

/-- A single phase begins at a specified program point. The vacant
slots are proved at entry and on each pass through a loop head. -/
structure PhaseCheck (scope : Scope) (q : CheckedProc) (pc : Nat) (empty : List Nat)
    (turn : Option Header) (plan : Protocol) : Prop where
  passes : ∀ {slots p policy σ} {oracle : Provider.Oracle σ} {m h trace point n k},
    scope.Includes p → slots.size = q.decl.slots.length → EmptyAt slots empty →
    Observes p policy oracle q pc slots m h trace point n k →
    Passes turn p policy oracle q ⟨slots,trace⟩ point n k plan trace

def checkPhase (scope : Scope) (q : CheckedProc) (pc : Nat) (empty : List Nat) (turn : Option Header)
    (plan : Protocol) : Result (PLift (PhaseCheck scope q pc empty turn plan)) := do
  let valid ← derive turn scope q q.code.size pc 0 (Registers.begin q.decl.slots.length empty) [] plan
  return ⟨⟨by
    intro slots _ _ _ _ _ _ trace _ _ _ admitted width vacant ran
    let env : Tape := ⟨slots,trace⟩
    apply valid.down (env := env) admitted rfl _ (by simp [Holds]) ran
    rw [← width]
    exact Agrees.begin env vacant⟩⟩

/-- Validate a single protocol against the selected frame. -/
def validate (q : CheckedProc) (plan : Protocol) (scope : Scope := none) : Result (PLift (Validation q plan scope)) := do
  let valid ← checkPhase scope q 0 (vacancies q) none plan
  return ⟨⟨by
    intro args _ _ _ _ _ _ _ _ _ _ admitted count ran
    have width : (entrySlots q args).size = q.decl.slots.length := by simp [entrySlots,Proc.slots,count]
    rcases valid.down.passes admitted width (vacancies_enter q count) ran with done | ⟨_,no,_⟩
    · exact done
    · contradiction⟩⟩

/-- A completed invocation follows the requested call and return protocol
with exactly the arguments and replies of its history. -/
theorem Validation.execution (valid : Validation q plan) (count : args.size = q.decl.args.length)
    (ran : Provider.Execution p policy oracle (Machine.frame q args) [] m h (.returned ok out) n k) :
    ∃ trace, History p policy oracle q 0 (entrySlots q args) m h trace ok out n k ∧
      Accepts ⟨entrySlots q args, trace⟩ ok out plan trace := by
  obtain ⟨trace, seen⟩ := History.ofExecution ran
  exact ⟨trace, seen, valid.accepts count seen⟩

end Vive.Compiler.Correspondence.Marked
