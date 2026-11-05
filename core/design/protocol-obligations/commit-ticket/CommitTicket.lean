import Vive.Interface
import Vive.Core.Check
import Vive.Core.Reference.Machine
import Vive.Compiler.Load

namespace CommitTicket
open Vive.Core Vive.Core.Reference Vive.Core.Reference.Machine

private def called : Instr → Option String
  | .step (.call name ..) .. => some name
  | _ => none

def Edge (p : Checked) (a b : String) : Prop :=
  ∃ proc ∈ p.procs, proc.decl.name = a ∧ ∃ i ∈ proc.code.toList, called i = some b

/-- All static call chains, including calls on unreachable branches. -/
inductive Chain (p : Checked) (root : String) : String → Prop where
  | root : Chain p root root
  | next : Chain p root a → Edge p a b → Chain p root b

def closed (p : Checked) (allowed : List String) : Bool :=
  p.procs.all fun proc => !allowed.contains proc.decl.name ||
    proc.code.toList.all fun i => (called i).elim true allowed.contains

theorem Chain.inside {p : Checked} {root n : String} (walk : Chain p root n)
    (h : closed p allowed = true) (first : root ∈ allowed) : n ∈ allowed := by
  induction walk with
  | root => exact first
  | next _ edge ih =>
    rcases edge with ⟨proc, member, rfl, i, present, calls⟩
    have per := List.all_eq_true.mp h proc member
    have body : proc.code.toList.all (fun q => (called q).elim true allowed.contains) = true := by
      simpa [ih] using per
    have target := List.all_eq_true.mp body i present
    simpa [calls] using target

private def observedFamily := ["resolve", "key", "raw_observe", "receipt"]

private def keyCode : Array Instr :=
  #[.step (.borrow 3 0 ⟨true,[0]⟩) 1 1, .step (.borrow 4 3 ⟨true,[0]⟩) 2 2,
    .step (.readRef 1 4) 3 3, .step (.drop 4) 4 4, .step (.borrow 4 3 ⟨true,[1]⟩) 5 5,
    .step (.readRef 2 4) 6 6, .step (.drop 4) 7 7, .step (.drop 3) 8 8, .ret true]

private def recognize (code : Array Instr) : Option (PLift (code = keyCode)) :=
  match h : code.toList with
  | [.step (.borrow 3 0 ⟨true,[0]⟩) 1 1, .step (.borrow 4 3 ⟨true,[0]⟩) 2 2,
     .step (.readRef 1 4) 3 3, .step (.drop 4) 4 4, .step (.borrow 4 3 ⟨true,[1]⟩) 5 5,
     .step (.readRef 2 4) 6 6, .step (.drop 4) 7 7, .step (.drop 3) 8 8, .ret true] =>
    some ⟨by cases code with | mk a => simp [keyCode] at h ⊢; exact h⟩
  | _ => none

structure Source where
  program : Checked
  key : CheckedProc
  submit : CheckedProc
  driver : CheckedProc
  reads : closed program observedFamily = true
  code : key.code = keyCode
  keyLocals : VacantLocals key 2
  submitLocals : VacantLocals submit 5
  openReady : submit.code[0]? = some (.step (.unpack 0 [3]) 1 1)
  wrapTicket : submit.code[1]? = some (.step (.pack 1 [3]) 2 2)
  writer : submit.code[5]? = some (.step (.call "raw_write" [] [5,6] []) 6 9)
  retry : driver.code[7]? = some (.step (.call "resolve" [] [8,9] []) 8 7)
  keyFound : findProc program "key" = .ok key
  keyLocal : key.decl.nativeLeaf.isSome = false

private def certify (p : Checked) (key : CheckedProc) (found : findProc p "key" = .ok key) : Result Source := do
  let submit ← findProc p "submit"
  let driver ← findProc p "drive"
  let raw ← findProc p "raw_write"
  unless raw.decl.foreignSymbol == some "ct_write" do throw "different writer"
  let some ⟨code⟩ := recognize key.code | throw "different instance projection"
  if reads : closed p observedFamily = true then
    if kn : VacantLocals key 2 then
      if sn : VacantLocals submit 5 then
        match a : (submit.code[0]? : Option Instr), b : (submit.code[1]? : Option Instr),
              c : (submit.code[5]? : Option Instr), d : (driver.code[7]? : Option Instr) with
        | some (.step (.unpack 0 [3]) 1 1), some (.step (.pack 1 [3]) 2 2),
          some (.step (.call "raw_write" [] [5,6] []) 6 9),
          some (.step (.call "resolve" [] [8,9] []) 8 7) =>
          if keyLocal : key.decl.nativeLeaf.isSome = false then
            return ⟨p,key,submit,driver,reads,code,kn,sn,a,b,c,d,found,keyLocal⟩
          else throw "key is foreign"
        | _, _, _, _ => throw "different submit or retry edge"
      else throw "different submit frame"
    else throw "different key frame"
  else throw "resolution calls outside its read/receipt family"

def fromSource : Result Source := do
  let p ← Vive.Compiler.fromFiles {texts := [("client.vive", include_str "client.vive"),
                        ("attempt.vive", include_str "attempt.vive")]}
  match h : findProc p "key" with
  | .ok key => certify p key h
  | .error e => throw e

theorem noResubmit (s : Source) : ¬ Chain s.program "resolve" "raw_write" := by
  intro walk
  have inner := walk.inside s.reads (by decide)
  simp [observedFamily] at inner

def ticket (site serial : UInt64) : Value := .record [.record [.word site, .word serial]]

structure State where
  frame : Frame
  stack : List Continuation
  mem : Memory

/-- A bounded sequence of ordinary machine steps, retaining the actual stack. -/
def ordinarySteps (p : Checked) : Nat → State → Result State
  | 0, c => pure c
  | n+1, c => do
    let .next f stack m ← Machine.advance p {} c.frame c.stack c.mem | throw "ordinary execution stopped"
    ordinarySteps p n ⟨f, stack, m⟩

private theorem nextPrefix (p : Checked)
    (h : Machine.advance p {} c.frame c.stack c.mem = .ok (.next f stack m)) :
    ordinarySteps p (n+1) c = ordinarySteps p n ⟨f,stack,m⟩ := by simp only [ordinarySteps, h, bind, Except.bind]

private theorem prefixExec (p : Checked) (h : ordinarySteps p n c = .ok d) (fuel : Nat) :
    Machine.exec p {} (n+fuel) c.frame c.stack c.mem = Machine.exec p {} fuel d.frame d.stack d.mem := by
  induction n generalizing c with
  | zero => cases h; simp
  | succ n ih =>
    cases a : Machine.advance p {} c.frame c.stack c.mem with
    | error => simp [ordinarySteps, a, bind, Except.bind] at h
    | ok v =>
      cases v with
      | stop => simp [ordinarySteps, a, bind, Except.bind, throw, Except.error] at h
      | next f k m =>
        simp only [ordinarySteps, a, bind, Except.bind] at h
        rw [Nat.succ_add, Machine.exec, a]
        exact ih h

private def dropMemory (slots : Slots) (m : Memory) (i : Nat) : Memory :=
  match runOp {} slots m (.drop i) with | .ok e => e.mem | .error _ => m

set_option maxRecDepth 2000 in
/-- The key body reaches its return with the two original words in order and
    its caller's continuation stack unchanged. -/
theorem keyPrefix (s : Source) (site serial : UInt64) (stack : List Continuation) (m : Memory) :
    let v := some (Value.reference (ticket site serial))
    ∃ final, ordinarySteps s.program 8 ⟨frame s.key #[v,none,none],stack,m⟩ =
      .ok ⟨⟨s.key, 8, #[v,some (.word site),some (.word serial),none,none]⟩,stack,final⟩ := by
  obtain ⟨p, proc, submit, driver, reads, h, n, rest⟩ := s
  change VacantLocals proc 2 at n
  let view := some (Value.reference (ticket site serial))
  let tx := some (Value.reference (.record [.word site, .word serial]))
  let a := some (Value.word site)
  let b := some (Value.word serial)
  let ra := some (Value.reference (.word site))
  let rb := some (Value.reference (.word serial))
  let atPc := fun pc x y z w => Frame.mk proc pc #[view, x, y, z, w]
  let m1 := dropMemory #[view, a, none, tx, ra] m 4
  let m2 := dropMemory #[view, a, b, tx, rb] m1 4
  let m3 := dropMemory #[view, a, b, tx, none] m2 3
  have entry : frame proc #[view, none, none] = atPc 0 none none none none := by
    simp only [frame, entry_vacant_locals n]
    rfl
  refine ⟨m3, ?_⟩
  change ordinarySteps p 8 ⟨frame proc #[view, none, none],stack,m⟩ = _
  rw [entry]
  refine (nextPrefix p (f := atPc 1 none none tx none) (stack := stack) (m := m) (by simp only [Machine.advance, atPc, h] <;> rfl)).trans ?_
  refine (nextPrefix p (f := atPc 2 none none tx ra) (stack := stack) (m := m) (by simp only [Machine.advance, atPc, h] <;> rfl)).trans ?_
  refine (nextPrefix p (f := atPc 3 a none tx ra) (stack := stack) (m := m) (by simp only [Machine.advance, atPc, h] <;> rfl)).trans ?_
  refine (nextPrefix p (f := atPc 4 a none tx none) (stack := stack) (m := m1) (by simp only [Machine.advance, atPc, h] <;> rfl)).trans ?_
  refine (nextPrefix p (f := atPc 5 a none tx rb) (stack := stack) (m := m1) (by simp only [Machine.advance, atPc, h] <;> rfl)).trans ?_
  refine (nextPrefix p (f := atPc 6 a b tx rb) (stack := stack) (m := m1) (by simp only [Machine.advance, atPc, h] <;> rfl)).trans ?_
  refine (nextPrefix p (f := atPc 7 a b tx none) (stack := stack) (m := m2) (by simp only [Machine.advance, atPc, h] <;> rfl)).trans ?_
  refine (nextPrefix p (f := atPc 8 a b none none) (stack := stack) (m := m3) (by simp only [Machine.advance, atPc, h] <;> rfl)).trans ?_
  rfl

/-- The actual checked key procedure returns both words in declaration order
    and retains the original ticket view. No foreign operation supplies them. -/
theorem keyWords (s : Source) (site serial : UInt64) (m : Memory) :
    ∃ final, Machine.exec s.program {} 9 (frame s.key #[some (.reference (ticket site serial)), none, none]) [] m =
      .ok (.returned true #[some (.reference (ticket site serial)), some (.word site),
                            some (.word serial), none, none], final) := by
  obtain ⟨final, ran⟩ := keyPrefix s site serial [] m
  refine ⟨final, (prefixExec _ ran 1).trans ?_⟩
  have ret : s.key.code[8]? = some (.ret true) := by rw [s.code]; rfl
  simp only [Machine.exec, Machine.advance, ret, bind, Except.bind]
  rfl

/-- Before the writer is eligible, the first two real instructions clear
    Prepared and put its exact transaction in CommitTicket. -/
theorem beforeWrite (s : Source) (tx : Value) (m : Memory) :
    let middle : Frame := ⟨s.submit, 1, #[none, none, none, some tx, none, none, none, none]⟩
    Machine.advance s.program {} (frame s.submit #[some (.record [tx]), none, none]) [] m =
      .ok (.next middle [] m) ∧
    Machine.advance s.program {} middle [] m =
      .ok (.next ⟨s.submit, 2, #[none, some (.record [tx]), none, none, none, none, none, none]⟩ [] m) := by
  constructor
  · simp only [Machine.advance, frame, entry_vacant_locals s.submitLocals, s.openReady]
    rfl
  · simp only [Machine.advance, s.wrapTicket]
    rfl

structure Observation where
  s : Source
  resolve : CheckedProc
  found : findProc s.program "resolve" = .ok resolve
  localBody : resolve.decl.nativeLeaf.isSome = false
  call : resolve.code[3]? = some (.step (.call "raw_observe" [] [3,4,5] []) 4 6)
  refused : resolve.code[6]? = some (.ret false)
  locals : VacantLocals resolve 4
  borrow : resolve.code[0]? = some (.step (.borrow 2 0 ⟨false,[]⟩) 1 1)
  keyCall : resolve.code[1]? = some (.step (.call "key" [] [2,3,4] []) 2 2)
  releaseView : resolve.code[2]? = some (.step (.drop 2) 3 3)

def observation : Result Observation := do
  let s ← fromSource
  match found : findProc s.program "resolve" with
  | .error e => throw e
  | .ok proc =>
    let raw ← findProc s.program "raw_observe"
    unless raw.decl.foreignSymbol == some "ct_observe" do throw "different observer"
    if localBody : proc.decl.nativeLeaf.isSome = false then
      match borrow : (proc.code[0]? : Option Instr), key : (proc.code[1]? : Option Instr),
            ended : (proc.code[2]? : Option Instr), call : (proc.code[3]? : Option Instr),
            refused : (proc.code[6]? : Option Instr) with
      | some (.step (.borrow 2 0 ⟨false,[]⟩) 1 1), some (.step (.call "key" [] [2,3,4] []) 2 2),
        some (.step (.drop 2) 3 3), some (.step (.call "raw_observe" [] [3,4,5] []) 4 6), some (.ret false) =>
        if arity : VacantLocals proc 4 then
          return ⟨s,proc,found,localBody,call,refused,arity,borrow,key,ended⟩
        else throw "different observation frame"
      | _, _, _, _, _ => throw "different observer or refusal"
    else throw "resolver is foreign"

private def caller (o : Observation) (site serial policy : UInt64) : Frame :=
  ⟨o.s.driver, 7, #[some (.word site),some (.word serial),some (.word policy),none,none,none,
                    none,none,some (ticket site serial),none]⟩

private def link (o : Observation) (site serial policy : UInt64) : Continuation :=
  let f := caller o site serial policy
  ⟨{ f with slots := moveArgs f.slots [8,9] }, [8,9], [], 8, 7⟩

theorem enterObservation (o : Observation) (site serial policy : UInt64) (m : Memory) :
    Machine.advance o.s.program {} (caller o site serial policy) [] m =
      .ok (.next (frame o.resolve #[some (ticket site serial),none]) [link o site serial policy] m) := by
  simp only [Machine.advance, caller, o.s.retry, prepare_empty, o.found, bind, Except.bind, o.localBody]
  rfl

/-- Once the ordinary key call has populated the two words, the actual
    observation offers exactly that pair. The staged foreign slots can be
    arbitrary: on refusal the real return restores the identical driver
    frame, with the original ticket and no receipt, at the retry site. -/
theorem stillUnknown (o : Observation) (site serial policy : UInt64) (back : Slots) (m : Memory) :
    let slots : Slots := #[some (ticket site serial),none,none,some (.word site),some (.word serial),none]
    let returned := restoreArgs (moveArgs slots [3,4,5]) [3,4,5] back
    o.resolve.code[3]? = some (.step (.call "raw_observe" [] [3,4,5] []) 4 6) ∧
    prepareCall slots [3,4,5] [] = .ok (some (#[some (.word site),some (.word serial),none],[])) ∧
    Machine.advance o.s.program {} ⟨o.resolve, 6, returned⟩ [link o site serial policy] m =
      .ok (.next (caller o site serial policy) [] m) := by
  refine ⟨o.call, rfl, ?_⟩
  simp only [Machine.advance, o.refused]
  rfl

/-- Only the trusted observer is supplied externally. Give the refused call
    any returned slots, then run the actual return instruction on the saved stack. -/
private def refuseLeaf (p : Checked) (back : Slots) (c : State) : Result (Slots × State) := do
  let some (.step (.call "raw_observe" [] args []) _ no) := c.frame.proc.code[c.frame.pc]? |
    throw "expected observer"
  let some (offered, parents) ← prepareCall c.frame.slots args [] | throw "observer arguments refused"
  let returned := restoreArgs (moveArgs c.frame.slots args) args (restoreParents parents back)
  let next ← ordinarySteps p 1 ⟨{c.frame with pc := no, slots := returned}, c.stack, c.mem⟩
  return (offered, next)

/-- Three machine steps enter the key helper. Eight reach its return. Two
    return to the resolver and drop the view. The refused leaf then runs the
    resolver's actual return. None of these segments resets the stack or slots. -/
def oneRefusal (p : Checked) (back : Slots) (c : State) : Result (Slots × State) := do
  let entered ← ordinarySteps p 3 c
  let projected ← ordinarySteps p 8 entered
  let observed ← ordinarySteps p 2 projected
  refuseLeaf p back observed

set_option maxRecDepth 3000 in
theorem completeRefusal (o : Observation) (site serial policy : UInt64) (back : Slots) (m : Memory) :
    ∃ after, oneRefusal o.s.program back ⟨caller o site serial policy,[],m⟩ =
      .ok (#[some (.word site),some (.word serial),none], ⟨caller o site serial policy,[],after⟩) := by
  let p := o.s.program
  let t := some (ticket site serial)
  let v := some (Value.reference (ticket site serial))
  let a := some (Value.word site)
  let b := some (Value.word serial)
  let stack := [link o site serial policy]
  let atPc := fun pc x y z w => Frame.mk o.resolve pc #[t,none,x,y,z,w]
  let k : Continuation := ⟨atPc 1 none none none none,[2,3,4],[],2,2⟩
  let keyEntry : State := ⟨frame o.s.key #[v,none,none], k :: stack, m⟩
  have entry : frame o.resolve #[t,none] = atPc 0 none none none none := by
    simp only [frame, entry_vacant_locals o.locals]
    rfl
  have lend : Machine.advance p {} (atPc 0 none none none none) stack m =
      .ok (.next (atPc 1 v none none none) stack m) := by
    simp only [Machine.advance, atPc, o.borrow]
    rfl
  have project : Machine.advance p {} (atPc 1 v none none none) stack m =
      .ok (.next keyEntry.frame keyEntry.stack m) := by
    simp only [Machine.advance, atPc, o.keyCall, prepare_empty, p, o.s.keyFound, bind, Except.bind, o.s.keyLocal]
    rfl
  have first : ordinarySteps p 3 ⟨caller o site serial policy,[],m⟩ = .ok keyEntry := by
    refine (nextPrefix p (enterObservation o site serial policy m)).trans ?_
    change ordinarySteps p 2 ⟨frame o.resolve #[t,none],stack,m⟩ = _
    rw [entry]
    refine (nextPrefix p lend).trans ?_
    exact (nextPrefix p project).trans rfl
  obtain ⟨keyMem, keyed⟩ := keyPrefix o.s site serial (k :: stack) m
  let keyRet : State := ⟨⟨o.s.key,8,#[v,a,b,none,none]⟩,k :: stack,keyMem⟩
  change ordinarySteps p 8 keyEntry = .ok keyRet at keyed
  let after := dropMemory #[t,none,v,a,b,none] keyMem 2
  let atLeaf : State := ⟨atPc 3 none a b none,stack,after⟩
  have retAt : o.s.key.code[8]? = some (.ret true) := by rw [o.s.code]; rfl
  have retKey : Machine.advance p {} keyRet.frame keyRet.stack keyRet.mem =
      .ok (.next (atPc 2 v a b none) stack keyMem) := by
    simp only [keyRet, Machine.advance, retAt]
    rfl
  have dropView : Machine.advance p {} (atPc 2 v a b none) stack keyMem =
      .ok (.next atLeaf.frame stack after) := by
    simp only [Machine.advance, atPc, o.releaseView]
    rfl
  have last : ordinarySteps p 2 keyRet = .ok atLeaf := by
    refine (nextPrefix p retKey).trans ?_
    exact (nextPrefix p dropView).trans rfl
  refine ⟨after, ?_⟩
  change oneRefusal p back ⟨caller o site serial policy,[],m⟩ = _
  simp only [oneRefusal, first, keyed, last, bind, Except.bind]
  obtain ⟨_, _, returned⟩ := stillUnknown o site serial policy back after
  change refuseLeaf p back atLeaf = _
  simp only [refuseLeaf, atLeaf, atPc, o.call, prepare_empty, bind, Except.bind]
  change (do
    let next ← ordinarySteps p 1 ⟨⟨o.resolve,6,restoreArgs (moveArgs #[t,none,none,a,b,none] [3,4,5])
      [3,4,5] back⟩, stack, after⟩
    pure (#[a,b,none],next)) = _
  rw [nextPrefix p returned]
  rfl

def refusals (p : Checked) : List Slots → State → Result (List Slots × State)
  | [], c => pure ([],c)
  | back :: rest, c => do
    let (actual, next) ← oneRefusal p back c
    let (later, final) ← refusals p rest next
    return (actual :: later, final)

/-- Every finite list of staged foreign refusals preserves the actual caller
    and returns no receipt. Every observation offers the original two words. -/
theorem finiteRefusals (o : Observation) (site serial policy : UInt64) (backs : List Slots) :
    ∀ m, ∃ after, refusals o.s.program backs ⟨caller o site serial policy,[],m⟩ =
      .ok (List.replicate backs.length #[some (.word site),some (.word serial),none],
           ⟨caller o site serial policy,[],after⟩) := by
  induction backs with
  | nil => intro m; exact ⟨m,rfl⟩
  | cons back rest ih =>
    intro m
    obtain ⟨mid, one⟩ := completeRefusal o site serial policy back m
    obtain ⟨after, more⟩ := ih mid
    refine ⟨after, ?_⟩
    simp only [refusals, one, more, bind, Except.bind, List.length_cons, List.replicate_succ]
    rfl

/-- The existing settlement model permits the same refusal after zero or one
    application. Blind resubmission really can apply twice in that model. -/
theorem ambiguous :
    let invoke := Vive.Interface.Settlement.invoke
    invoke .submit 0 ⟨false,false⟩ = some (false,0) ∧
    invoke .submit 0 ⟨true,false⟩ = some (false,1) ∧
    invoke .submit 1 ⟨true,true⟩ = some (true,2) ∧
    Vive.Interface.Settlement.api.rule .uncertain .submit = none := ⟨rfl, rfl, rfl, rfl⟩

end CommitTicket

#eval show IO Unit from do
  let o ← IO.ofExcept CommitTicket.observation
  IO.println s!"checked {o.s.key.decl.name}, {o.s.submit.decl.name}, {o.resolve.decl.name}, {o.s.driver.decl.name} and resolution call closure"
#print axioms CommitTicket.noResubmit
#print axioms CommitTicket.keyWords
#print axioms CommitTicket.beforeWrite
#print axioms CommitTicket.enterObservation
#print axioms CommitTicket.stillUnknown
#print axioms CommitTicket.completeRefusal
#print axioms CommitTicket.finiteRefusals
#print axioms CommitTicket.ambiguous
