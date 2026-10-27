import Vive.Interface
import Vive.Values.Check
import Vive.Values.Reference.Machine

namespace CommitTicket
open Vive.Values Vive.Values.Reference Vive.Values.Reference.Machine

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
  #[.step (.borrowField 3 0 0) 1 1, .step (.borrowField 4 3 0) 2 2,
    .step (.readRef 1 4) 3 3, .step (.drop 4) 4 4, .step (.borrowField 4 3 1) 5 5,
    .step (.readRef 2 4) 6 6, .step (.drop 4) 7 7, .step (.drop 3) 8 8, .ret true]

private def recognize (code : Array Instr) : Option (PLift (code = keyCode)) :=
  match h : code.toList with
  | [.step (.borrowField 3 0 0) 1 1, .step (.borrowField 4 3 0) 2 2,
     .step (.readRef 1 4) 3 3, .step (.drop 4) 4 4, .step (.borrowField 4 3 1) 5 5,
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
  keyLocals : key.decl.locals.length = 2
  submitLocals : submit.decl.locals.length = 5
  openReady : submit.code[0]? = some (.step (.unpack 0 [3]) 1 1)
  wrapTicket : submit.code[1]? = some (.step (.pack 1 [3]) 2 2)
  writer : submit.code[5]? = some (.step (.call "raw_write" [] [5,6] []) 6 9)
  retry : driver.code[7]? = some (.step (.call "resolve" [] [8,9] []) 8 7)

def fromSource : Result Source := do
  let p ← parseProgram [("client.vive", include_str "client.vive"),
                        ("attempt.vive", include_str "attempt.vive")] >>= check
  let key ← findProc p "key"
  let submit ← findProc p "submit"
  let driver ← findProc p "drive"
  let raw ← findProc p "raw_write"
  unless raw.decl.foreignSymbol == some "ct_write" do throw "different writer"
  let some ⟨code⟩ := recognize key.code | throw "different instance projection"
  if reads : closed p observedFamily = true then
    if kn : key.decl.locals.length = 2 then
      if sn : submit.decl.locals.length = 5 then
        match a : (submit.code[0]? : Option Instr), b : (submit.code[1]? : Option Instr),
              c : (submit.code[5]? : Option Instr), d : (driver.code[7]? : Option Instr) with
        | some (.step (.unpack 0 [3]) 1 1), some (.step (.pack 1 [3]) 2 2),
          some (.step (.call "raw_write" [] [5,6] []) 6 9),
          some (.step (.call "resolve" [] [8,9] []) 8 7) =>
          return ⟨p,key,submit,driver,reads,code,kn,sn,a,b,c,d⟩
        | _, _, _, _ => throw "different submit or retry edge"
      else throw "different submit frame"
    else throw "different key frame"
  else throw "resolution calls outside its read/receipt family"

theorem noResubmit (s : Source) : ¬ Chain s.program "resolve" "raw_write" := by
  intro walk
  have inner := walk.inside s.reads (by decide)
  simp [observedFamily] at inner

def ticket (site serial : UInt64) : Value := .record [.record [.word site, .word serial]]

private theorem nextExec (p : Checked) (h : Machine.advance p {} f [] m = .ok (.next g [] after)) :
    Machine.exec p {} (n+1) f [] m = Machine.exec p {} n g [] after := by
  simp only [Machine.exec, h, bind, Except.bind]

private def dropMemory (slots : Slots) (m : Memory) (i : Nat) : Memory :=
  match runOp {} slots m (.drop i) with | .ok e => e.mem | .error _ => m

set_option maxRecDepth 2000 in
/-- The actual checked key procedure returns both words in declaration order
    and retains the original ticket view. No foreign operation supplies them. -/
theorem keyWords (s : Source) (site serial : UInt64) (m : Memory) :
    ∃ final, Machine.exec s.program {} 9 (frame s.key #[some (.reference (ticket site serial)), none, none]) [] m =
      .ok (.returned true #[some (.reference (ticket site serial)), some (.word site),
                            some (.word serial), none, none], final) := by
  obtain ⟨p, ⟨decl, body, unwind⟩, submit, driver, reads, h, n, rest⟩ := s
  change body = keyCode at h
  subst body
  change decl.locals.length = 2 at n
  let proc : CheckedProc := ⟨decl, keyCode, unwind⟩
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
    simp only [frame, entrySlots, proc, n]
    rfl
  refine ⟨m3, ?_⟩
  change Machine.exec p {} 9 (frame proc #[view, none, none]) [] m = _
  rw [entry]
  refine (nextExec p (g := atPc 1 none none tx none) (after := m) (by rfl)).trans ?_
  refine (nextExec p (g := atPc 2 none none tx ra) (after := m) (by rfl)).trans ?_
  refine (nextExec p (g := atPc 3 a none tx ra) (after := m) (by rfl)).trans ?_
  refine (nextExec p (g := atPc 4 a none tx none) (after := m1) (by rfl)).trans ?_
  refine (nextExec p (g := atPc 5 a none tx rb) (after := m1) (by rfl)).trans ?_
  refine (nextExec p (g := atPc 6 a b tx rb) (after := m1) (by rfl)).trans ?_
  refine (nextExec p (g := atPc 7 a b tx none) (after := m2) (by rfl)).trans ?_
  refine (nextExec p (g := atPc 8 a b none none) (after := m3) (by rfl)).trans ?_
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
  · simp only [Machine.advance, frame, entrySlots, s.submitLocals, s.openReady]
    rfl
  · simp only [Machine.advance, s.wrapTicket]
    rfl

structure Observation where
  s : Source
  resolve : CheckedProc
  found : findProc s.program "resolve" = .ok resolve
  localBody : resolve.decl.foreignSymbol = none
  call : resolve.code[3]? = some (.step (.call "raw_observe" [] [3,4,5] []) 4 6)
  refused : resolve.code[6]? = some (.ret false)

def observation : Result Observation := do
  let s ← fromSource
  match found : findProc s.program "resolve" with
  | .error e => throw e
  | .ok proc =>
    let raw ← findProc s.program "raw_observe"
    unless raw.decl.foreignSymbol == some "ct_observe" do throw "different observer"
    if localBody : proc.decl.foreignSymbol = none then
      match call : (proc.code[3]? : Option Instr), refused : (proc.code[6]? : Option Instr) with
      | some (.step (.call "raw_observe" [] [3,4,5] []) 4 6), some (.ret false) =>
        return ⟨s,proc,found,localBody,call,refused⟩
      | _, _ => throw "different observer or refusal"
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
#print axioms CommitTicket.ambiguous
