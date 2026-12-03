-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Ops
import Vive.Compiler.Correspondence.Marked.Items
import Vive.Compiler.Correspondence.Marked.Text
import Vive.Compiler.Correspondence.Marked.Retention
import Vive.Compiler.Correspondence.Marked.WordReturns
import Vive.Compiler.Correspondence.Marked.Round
import Vive.Compiler.Correspondence.Marked.Suggest

/-! Check the protocol against the executable instructions of a selected
procedure. Only the protocol and values identified by concrete call
positions are used as goals. Every branch either follows from an earlier
comparison or has both successors checked. -/

namespace Vive.Compiler.Correspondence.Marked
open Core Reference

variable {scope : Scope} {turn : Option Header}

private def Valid (turn : Option Header) (scope : Scope) (q : CheckedProc) (pc index : Nat) (regs : Registers)
    (facts : Facts) (plan : Protocol) (fresh : Bool := false) : Prop :=
  ∀ {env slots p policy σ} {oracle : Provider.Oracle σ} {m h trace point n k},
    scope.Includes p → env.calls.drop index = trace → Agrees env regs slots → Holds env facts →
    ∀ {d} {run : Observes p policy oracle q pc slots m h trace point n k}, Depth run d →
      Passes turn p policy oracle q env point n k plan trace (some (depthLimit fresh d))

private theorem Valid.weaken (v : Valid turn scope q pc i regs facts plan true) :
    Valid turn scope q pc i regs facts plan fresh := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ admitted tape agree known _ _ cost
  exact (v admitted tape agree known cost).extend

private theorem Valid.reduce (tail : Valid turn scope q pc i regs facts (plan.reduce facts) fresh) :
    Valid turn scope q pc i regs facts plan fresh := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ admitted tape agree known _ path run
  exact (tail admitted tape agree known run).ofReduce known

private theorem Valid.returns (site : q.code[pc]? = some (.ret ok)) (written : binds regs outputs) :
    Valid turn scope q pc i regs facts (.returns ok outputs) true := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ admitted _ agree _ _ path run
  cases run <;> simp_all only [Option.some.injEq, reduceCtorEq, IR.Instruction.ret.injEq]
  exact .inl (.returns (agree.fits written))

private theorem Valid.jump (site : q.code[pc]? = some (.jump next)) (rest : Valid turn scope q next i regs facts plan) :
    Valid turn scope q pc i regs facts plan true := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ admitted tape agree known _ path run
  cases run <;> simp_all only [Option.some.injEq, reduceCtorEq, IR.Instruction.jump.injEq]
  rename_i _ tail
  exact rest admitted tape agree known tail

private theorem noInteraction (step : Marked.transfer regs op = some pair) : interactions s out op = [] := by
  cases op <;> first | rfl | contradiction | (rename_i h; cases h <;> first | rfl | contradiction)

private theorem noTestInteraction (check : inspect regs op = some pair) : interactions s out op = [] := by
  cases op <;> first | rfl | contradiction | (rename_i h; cases h <;> first | rfl | contradiction)

private theorem Valid.transfer (site : q.code[pc]? = some (.step op yes no))
    (absent : releaseAt q op = none)
    (step : Marked.transfer regs op = some (bit, next))
    (rest : Valid turn scope q (if bit then yes else no) i next facts plan) :
    Valid turn scope q pc i regs facts plan true := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ admitted tape agree known _ path run
  cases run <;> simp_all only [Option.some.injEq, reduceCtorEq, IR.Instruction.step.injEq, false_and]
  case op hit raw tail =>
    obtain ⟨same, transferred⟩ := agree.transfer step raw
    subst bit
    simp only [effects,noInteraction step,List.append_nil,releases, absent, Option.map_none, Option.toList_none, List.nil_append] at tape ⊢
    exact rest admitted tape transferred known tail
  all_goals rw [← site.1] at step; contradiction

private theorem noRelease (check : inspect regs op = some pair) : releaseAt q op = none := by
  cases op <;> first | rfl | contradiction

private theorem Valid.branch (site : q.code[pc]? = some (.step op yes no))
    (check : inspect regs op = some (t, updated))
    (next : ∀ bit, (∀ v, t.known facts = some v → bit = v) →
      Valid turn scope q (if bit then yes else no) i (if bit then updated else regs) ((t, bit) :: facts) plan) :
    Valid turn scope q pc i regs facts plan true := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ admitted tape agree known _ path run
  cases run <;> simp_all only [Option.some.injEq, reduceCtorEq, IR.Instruction.step.injEq, false_and]
  case op fetch raw tail =>
    simp only [effects,noTestInteraction check,List.append_nil,releases, noRelease check, Option.map_none, Option.toList_none, List.nil_append] at tape ⊢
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
  | request | denied | call | native | text | item =>
    simp_all only [Option.some.injEq, IR.Instruction.step.injEq] <;> first
      | contradiction
      | rw [← site.1] at check; contradiction

private theorem Valid.selfEdge
    (site : q.code[pc]? = some (.step op yes pc)) (check : inspect regs op = some (t, after))
    : Valid turn scope q pc i regs ((t,false)::facts) plan := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ agree known _ path run
  exact (noObservation path site check agree (List.forall_mem_cons.mp known).1).elim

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
    Valid turn scope q pc i regs facts (.call .release inputs next) true := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ admitted tape agree known _ path run
  have eq := releaseAt_drop recorded
  subst op
  cases run <;> simp_all only [Option.some.injEq, reduceCtorEq, IR.Instruction.step.injEq, false_and]
  case release fetch mark live =>
    exact .inl (.request ((agree.actuals [_]).fits actual))
  case op fetch raw tail =>
    obtain ⟨_,_,done⟩ := Result.bind_ok raw
    cases done
    simp only [effects,interactions,items,List.append_nil,releases, recorded, Option.map_some, Option.toList_some, List.singleton_append] at tape ⊢
    exact .call rfl ((agree.actuals [slot]).fits actual) (rest admitted (tape_next tape).2 (agree.clear slot) known tail)

private theorem Valid.text (site : q.code[pc]? = some (.step (.host (.textEq x y)) yes no))
    (inputs : binds (Registers.actuals regs [x,y]) args)
    (rest : ∀ b, Valid turn scope q (if b then yes else no) (i+1) regs facts (next b)) :
    Valid turn scope q pc i regs facts (.call .textEq args next) true := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ admitted tape agree known _ path run
  cases run <;> simp_all only [Option.some.injEq,reduceCtorEq,IR.Instruction.step.injEq,false_and]
  case release => contradiction
  case text =>
    obtain ⟨oper, _⟩ := site
    cases oper
    exact .inl (.request ((agree.actuals [_,_]).fits inputs))
  case op fetch raw tail =>
    simp only [effects,interactions,releases,releaseAt,Option.map_none,Option.toList_none,List.nil_append,
      List.singleton_append] at tape ⊢
    have same := (comparedText raw).2.1
    exact .call rfl ((agree.actuals [x,y]).fits inputs)
      (rest _ admitted (tape_next tape).2 (by rwa [same]) known tail)

private theorem Valid.item (site : q.code[pc]? = some (.step (.exchange buf (.lit ix) elem) yes no))
    (bounds : buf < regs.size ∧ elem < regs.size ∧ buf ≠ elem)
    (inputs : binds (Registers.actuals regs [buf,elem]) args)
    (rest : ∀ b, Valid turn scope q (if b then yes else no) (i+1) (regs.updated buf elem i) facts (next b)) :
    Valid turn scope q pc i regs facts (.call (.item ix) args next) true := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ admitted tape agree known _ path run
  cases run <;> simp_all only [Option.some.injEq,reduceCtorEq,IR.Instruction.step.injEq,false_and]
  case release => contradiction
  case item =>
    obtain ⟨oper, _⟩ := site
    cases oper
    exact .inl (.request ((agree.actuals [_,_]).fits inputs))
  case op fetch raw tail =>
    simp only [effects,interactions,items,releases,releaseAt,Option.map_none,Option.toList_none,List.nil_append,
      List.singleton_append] at tape ⊢
    obtain ⟨found,after_⟩ := tape_next tape
    exact .call rfl ((agree.actuals [buf,elem]).fits inputs)
      (rest _ admitted after_ (agree.updated bounds found raw) known tail)

private theorem Valid.call (site : q.code[pc]? = some (.step (.call name types args []) yes no))
    (actuals : binds (Registers.actuals regs args) inputs)
    (rest : ∀ bit, scope.possible name bit → Valid turn scope q (if bit then yes else no) (i+1) (regs.resume args i (scope.retains name args.length))
      (scope.informed name args.length i bit facts) (next bit)) :
    Valid turn scope q pc i regs facts (.call (.procedure name) inputs next) true := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ admitted tape agree known _ path run
  cases run <;> simp_all only [Option.some.injEq, reduceCtorEq, IR.Instruction.step.injEq, Operation.call.injEq]
  case op fetch ran tail => simp [runOp, throw] at ran
  case release fetch mark live => contradiction
  case item => simp_all
  case text => simp_all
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
        admitted suffix (agree.resume reply args (scope.retains name args.length) (by
          intro j retained
          first
          | exact Scope.preserved admitted (by assumption) (by assumption) (by simpa using retained)
          | rw [Scope.nativeUntracked admitted (by assumption) (by assumption)] at retained
            contradiction))
        (Scope.replyFacts known reply (by
          first
          | exact Scope.limitNative admitted (by assumption) (by assumption)
          | have info := Scope.limitLocal admitted (by assumption) (by assumption) (by assumption)
            simpa using info)) tail)

private theorem Valid.free : Valid turn scope q pc i regs facts .free fresh := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ admitted _ _ _ _ _ _
  exact .inl .free

private def isFree : Protocol → Bool
  | .free => true
  | _ => false

private theorem Valid.unconstrained (unused : isFree plan) : Valid turn scope q pc i regs facts plan fresh := by
  cases plan <;> first | exact Valid.free | contradiction

private def checkpoint (turn : Option Header) (scope : Scope) (q : CheckedProc) (pc index : Nat)
    (regs : Registers) (facts : Facts) (plan : Protocol) : Option (Result (PLift (Valid turn scope q pc index regs facts plan))) :=
  match turn, plan with
  | some head, .again values =>
    if at_ : head.pc = pc then
      if ready : head.prepared regs values facts q.decl.slots.length then
        some (.ok ⟨by
          intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ agree known _ path run
          subst pc
          exact .inr ⟨head,rfl,head.ready ready known agree ⟨path,_,run,Nat.lt_succ_self _⟩⟩⟩)
      else some (.error s!"PC {pc}: loop-carried bindings differ")
    else none
  | _, _ => none

private abbrev Check (turn : Option Header) (scope : Scope) (q : CheckedProc) (pc index : Nat)
    (regs : Registers) (facts : Facts) (goal : Protocol) (fresh : Bool := false) :=
  Result (PLift (Valid turn scope q pc index regs facts goal fresh))

private abbrev Visit (turn : Option Header) (scope : Scope) (q : CheckedProc) (fresh : Bool := false) :=
  (pc index : Nat) → (regs : Registers) → (facts : Facts) → (goal : Protocol) → Check turn scope q pc index regs facts goal fresh

/-- Validate exactly the successor obligations that remain possible. -/
def branches (possible : Bool → Bool) {P : Bool → Prop} (check : ∀ b, Result (PLift (P b))) :
    Result (PLift (∀ b, possible b → P b)) := do
  let visit (b : Bool) : Result (PLift (possible b → P b)) := do
    if hit : possible b then
      let valid ← check b
      return ⟨fun _ => valid.down⟩
    else return ⟨fun h => (hit h).elim⟩
  let y ← visit true
  let n ← visit false
  return ⟨fun b => by cases b <;> first | exact y.down | exact n.down⟩

private def checkCall (visit : Visit turn scope q) (index : Nat) (regs : Registers) (facts : Facts)
    (site : q.code[pc]? = some (.step (.call name types args []) yes no)) (goal : Protocol) :
    Check turn scope q pc index regs facts goal true :=
  match goal with
  | .call expected inputs next =>
    if target : expected = .procedure name then
      if owned : binds (regs.actuals args) inputs then do
        let after := regs.resume args index (scope.retains name args.length)
        let valid ← branches (scope.possible name) fun b =>
          visit (if b then yes else no) (index+1) after (scope.informed name args.length index b facts) (next b)
        return ⟨by subst expected; exact Valid.call site owned valid.down⟩
      else .error s!"PC {pc}: '{name}' receives a different value"
    else .error s!"PC {pc}: expected '{expected}', reached '{name}'"
  | _ => .error s!"PC {pc}: unexpected call '{name}'"

private def checkRelease (visit : Visit turn scope q) (index : Nat) (regs : Registers) (facts : Facts)
    (site : q.code[pc]? = some (.step op yes no)) (mark : releaseAt q op = some slot) (goal : Protocol) :
    Check turn scope q pc index regs facts goal true :=
  match goal with
  | .call .release inputs next =>
    if actual : binds (regs.actuals [slot]) inputs then do
      let rest ← visit yes (index+1) (regs.set! slot .vacant) facts (next true)
      return ⟨Valid.release site mark actual rest.down⟩
    else .error s!"PC {pc}: retiring a different nominal value"
  | _ => .error s!"PC {pc}: unexpected release at slot {slot}"

theorem permitted {hint : Option Bool} {bit : Bool} (found : ∀ v, hint = some v → bit = v) :
    (hint.getD bit == bit) = true := by
  cases hint with
  | none => simp
  | some b => simp [found b rfl]

private theorem Valid.select (site : q.code[pc]? = some (.step (.select fn dst a b y n) yes no))
    (test : t = Test.mk fn (regs.read a) (regs.read b))
    (next : ∀ bit, ((t.known facts).getD bit == bit) →
      Valid turn scope q yes i (regs.set! dst (regs.read (if bit then y else n))) ((t,bit)::facts) plan) :
    Valid turn scope q pc i regs facts plan true := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ admitted tape agree known _ path run
  cases run <;> simp_all only [Option.some.injEq, reduceCtorEq, IR.Instruction.step.injEq, false_and]
  case release => contradiction
  case op fetch raw tail =>
    obtain ⟨bit,value,ok,slots⟩ := agree.select raw
    simp only [ok,if_true] at tail
    apply next bit (permitted (fun _ h => Option.some.inj (value.symm.trans (Test.known_sound known h))))
      admitted tape slots (known.add value) tail

private def checkSelect (visit : Visit turn scope q) (index : Nat) (regs : Registers) (facts : Facts)
    (site : q.code[pc]? = some (.step (.select fn dst a b y n) yes no)) (goal : Protocol) :
    Check turn scope q pc index regs facts goal true := do
  let t := Test.mk fn (regs.read a) (regs.read b)
  let valid ← branches (fun b => (t.known facts).getD b == b) fun bit =>
    visit yes index (regs.set! dst (regs.read (if bit then y else n))) ((t,bit)::facts) goal
  return ⟨Valid.select site rfl valid.down⟩

private def checkBranch (visit : Visit turn scope q) (index : Nat) (regs : Registers) (facts : Facts)
    (site : q.code[pc]? = some (.step op yes no)) (test : inspect regs op = some (t, updated)) (goal : Protocol) :
    Check turn scope q pc index regs facts goal true := do
  let go (b : Bool) : Check turn scope q (if b then yes else no) index (if b then updated else regs)
      ((t,b)::facts) goal :=
    if fixed : b = false ∧ no = pc then
      .ok ⟨by obtain ⟨rfl,rfl⟩ := fixed; exact Valid.selfEdge site test⟩
    else visit (if b then yes else no) index (if b then updated else regs) ((t,b)::facts) goal
  let hint := t.known facts
  let valid ← branches (fun b => hint.getD b == b) go
  return ⟨Valid.branch site test fun b h => valid.down b (permitted h)⟩

/-- Format through the existing representation instance. Specializing
this diagnostic in each branch duplicates the large Core opcode renderer. -/
@[noinline, nospecialize] private def detail [Repr α] (v : α) := reprStr v

private def checkOp (visit : Visit turn scope q) (index : Nat) (regs : Registers) (facts : Facts)
    (site : q.code[pc]? = some (.step op yes no)) (goal : Protocol) : Check turn scope q pc index regs facts goal true :=
  match mark : releaseAt q op with
  | some _ => checkRelease visit index regs facts site mark goal
  | none => match checked : inspect regs op with
    | some (_,_) => checkBranch visit index regs facts site checked goal
    | none => match move : transfer regs op with
      | some (bit,after) => do
        let rest ← visit (if bit then yes else no) index after facts goal
        return ⟨Valid.transfer site mark move rest.down⟩
      | none => .error s!"PC {pc}: unsupported ownership operation {detail op}"

private def checkReturn (turn : Option Header) (scope : Scope) (q : CheckedProc) (index : Nat)
    (regs : Registers) (facts : Facts) (site : q.code[pc]? = some (.ret ok)) (goal : Protocol) :
    Check turn scope q pc index regs facts goal true :=
  match goal with
  | .returns answer expected =>
    if bit : answer = ok then
      if output : binds regs expected then .ok ⟨by subst answer; exact Valid.returns site output⟩
      else .error s!"PC {pc}: published payload differs from the source result"
    else .error s!"PC {pc}: expected {if answer then "a normal return" else "a trap"}"
  | _ => .error s!"PC {pc}: return before completing the ownership protocol"


private def checkText (visit : Visit turn scope q) (index : Nat) (regs : Registers) (facts : Facts)
    (site : q.code[pc]? = some (.step (.host (.textEq x y)) yes no)) (goal : Protocol) :
    Check turn scope q pc index regs facts goal true :=
  match goal with
  | .call .textEq inputs next =>
    if valid : binds (regs.actuals [x,y]) inputs then do
      let equal ← visit yes (index+1) regs facts (next true)
      let different ← visit no (index+1) regs facts (next false)
      return ⟨Valid.text site valid (fun b => by cases b <;> first | exact equal.down | exact different.down)⟩
    else .error s!"PC {pc}: host text operands differ"
  | _ => .error s!"PC {pc}: unexpected host text comparison"

private def checkItem (visit : Visit turn scope q) (index : Nat) (regs : Registers) (facts : Facts)
    (site : q.code[pc]? = some (.step (.exchange buf (.lit ix) elem) yes no)) (goal : Protocol) :
    Check turn scope q pc index regs facts goal true :=
  match goal with
  | .call (.item k) inputs next =>
    if same : ix = k then
      if valid : buf < regs.size ∧ elem < regs.size ∧ buf ≠ elem ∧ binds (regs.actuals [buf,elem]) inputs then do
        let tail ← branches (fun _ => true) fun b =>
          visit (if b then yes else no) (index+1) (regs.updated buf elem index) facts (next b)
        return ⟨by
          subst k
          exact Valid.item site ⟨valid.1,valid.2.1,valid.2.2.1⟩ valid.2.2.2 (fun b => tail.down b rfl)⟩
      else .error s!"PC {pc}: differing exchange operands"
    else .error s!"PC {pc}: different exchange index"
  | _ => .error s!"PC {pc}: unexpected item exchange"

private def checkInstr (visit : Visit turn scope q) (pc index : Nat) (regs : Registers) (facts : Facts)
    (goal : Protocol) : Check turn scope q pc index regs facts goal true :=
  match site : q.code[pc]? with
  | some (.ret _) => checkReturn turn scope q index regs facts site goal
  | some (.jump dst) => do
    let valid ← visit dst index regs facts goal
    return ⟨Valid.jump site valid.down⟩
  | some (.step (.host (.textEq ..)) ..) => checkText visit index regs facts site goal
  | some (.step (.exchange _ (.lit _) _) ..) => checkItem visit index regs facts site goal
  | some (.step (.select ..) ..) => checkSelect visit index regs facts site goal
  | some (.step (.call _ _ _ []) ..) => checkCall visit index regs facts site goal
  | some (.step ..) => checkOp visit index regs facts site goal
  | _ => .error s!"PC {pc}: missing instruction or Core fault"

private theorem Valid.phase {cs : Snapshot}
    (valid : Valid turn scope q pc 0 (cs.regs q.decl.slots.length empty) cs.facts plan fresh) :
    PhaseCheck scope q pc empty turn plan cs fresh := by
  constructor
  intro slots _ _ _ _ _ _ trace _ _ _ admitted width vacant held _ _ ran
  let env : Tape := ⟨slots,trace⟩
  apply valid (env := env) admitted rfl _ (Limits.start held.1 trace) ran
  rw [← width]
  exact Snapshot.started held vacant

private theorem Valid.enter {xs : SavedInputs} (pinned : pin layout xs.values = some bs)
    (ready : binds regs bs) (size : regs.size = q.decl.slots.length)
    (limits : Snapshot.checked cs regs facts)
    (phase : PhaseCheck scope q pc [] (some (.recurrent pc cs)) (round layout) cs true) :
    Valid turn scope q pc i regs facts (.enter xs round) true := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ admitted _ agree known _ path run
  obtain ⟨_,_,visits,final⟩ := phase.repeats admitted (agree.size.symm.trans size) (Snapshot.sound limits agree known) run
  exact .inl (.enter ⟨bs,pinned,agree.fits ready⟩ visits final)

private def enter (visit : (turn : Option Header) → Visit turn scope q true) (pc index : Nat)
    (regs : Registers) (facts : Facts) (goal : Protocol) : Option (Check turn scope q pc index regs facts goal true) :=
  match goal with
  | .enter xs round =>
    if let some last := lastEdge q pc then some <| do
      let (cs,ps) ← suggest q pc last regs facts xs scope
      match pinned : pin ps xs.values with
      | none => throw s!"PC {pc}: incomplete lexical placement"
      | some values =>
        if valid : binds regs values ∧ regs.size = q.decl.slots.length then
          let next := round ps
          if bounds : cs.checked regs facts then
            let phase ← visit (some (.recurrent pc cs)) pc 0 (cs.regs q.decl.slots.length []) cs.facts next
            return ⟨Valid.enter pinned valid.1 valid.2 bounds (Valid.phase phase.down)⟩
          else throw s!"PC {pc}: unproved word limits"
        else throw s!"PC {pc}: invalid lexical placement"
    else none
  | _ => none

/-- The first instruction of a round must precede its own backedge.
At later instructions the remaining transition count already decreased. -/
private def derive (turn : Option Header) (scope : Scope) (q : CheckedProc) (fuel : Nat) (fresh : Bool)
    (pc index : Nat) (regs : Registers) (facts : Facts) (plan : Protocol) : Check turn scope q pc index regs facts plan fresh := do
  let goal := plan.reduce facts
  if let .unsupported reason := goal then throw reason
  if end_ : isFree goal then return ⟨Valid.reduce (Valid.unconstrained end_)⟩
  if past : fresh = false then
    if let some next := checkpoint turn scope q pc index regs facts goal then
      let valid ← next
      return ⟨by subst fresh; exact Valid.reduce valid.down⟩
  match fuel with
  | 0 => throw s!"PC {pc}: possible cycle during ownership validation"
  | depth+1 =>
    if let some cycle := enter (turn := turn) (fun head => derive head scope q depth true) pc index regs facts goal then
      let valid ← cycle
      return ⟨Valid.reduce (Valid.weaken valid.down)⟩
    let checked ← checkInstr (derive turn scope q depth false) pc index regs facts goal
    return ⟨Valid.reduce (Valid.weaken checked.down)⟩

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

def checkPhase (scope : Scope) (q : CheckedProc) (pc : Nat) (empty : List Nat) (turn : Option Header)
    (plan : Protocol) : Result (PLift (PhaseCheck scope q pc empty turn plan)) := do
  let valid ← derive turn scope q (2*q.code.size) false pc 0 (Registers.begin q.decl.slots.length empty) [] plan
  return ⟨Valid.phase (cs := {}) valid.down⟩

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
