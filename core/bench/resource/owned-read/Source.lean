import Vive.Compiler.Load
import Vive.Core.Run
import Vive.DeviceGrants

namespace Vive.Core.OwnedRead
open Reference

private def matched : Array Instr := #[
  .step (.unpack 0 [2]) 1 1,
  .step (.cmp .eq (.reg 2) (.reg 1)) 2 4,
  .step (.pack 0 [2]) 3 3, .ret true,
  .step (.pack 0 [2]) 5 5, .ret false]

private def renewed : Array Instr := #[
  .step (.unpack 1 [3]) 1 1, .step (.unpack 3 [4]) 2 2,
  .step (.cmp .lt (.reg 4) (.lit 18446744073709551615)) 3 7,
  .step (.bin .add 4 (.reg 4) (.lit 1)) 4 4,
  .step (.pack 3 [4]) 5 5, .step (.pack 2 [3]) 6 6, .ret true, .ret false]

private def matchWitness (d : CheckedProc) : Option (PLift (d.code = matched)) :=
  match found : d.code.toList with
  | [.step (.unpack 0 [2]) 1 1, .step (.cmp .eq (.reg 2) (.reg 1)) 2 4,
    .step (.pack 0 [2]) 3 3, .ret true, .step (.pack 0 [2]) 5 5, .ret false] =>
    some ⟨by apply Array.toList_inj.mp; rw [found]; rfl⟩
  | _ => none

private def renewWitness (d : CheckedProc) : Option (PLift (d.code = renewed)) :=
  match found : d.code.toList with
  | [.step (.unpack 1 [3]) 1 1, .step (.unpack 3 [4]) 2 2,
    .step (.cmp .lt (.reg 4) (.lit 18446744073709551615)) 3 7,
    .step (.bin .add 4 (.reg 4) (.lit 1)) 4 4,
    .step (.pack 3 [4]) 5 5, .step (.pack 2 [3]) 6 6, .ret true, .ret false] =>
    some ⟨by apply Array.toList_inj.mp; rw [found]; rfl⟩
  | _ => none

private def checked := (Vive.Compiler.fromFiles {texts := [("protocol.vive", include_str "protocol.vive")]}).toOption
#guard checked.any fun p =>
  (p.findProc? "matches").any (matchWitness · |>.isSome) &&
  (p.findProc? "recycle").any (renewWitness · |>.isSome)

private def matchingSlots (gen received : UInt64) : Slots :=
  #[some (.record [.word gen]), some (.word received), none]

private theorem match_exec (p : Checked) (d : CheckedProc) (body : d.code = matched)
    (policy : RunPolicy) (mem : Memory) (gen received : UInt64) (stack : List Machine.Continuation) (fuel : Nat) :
    Machine.exec p policy (fuel+4) ⟨d,0,matchingSlots gen received⟩ stack mem =
    match stack with
    | [] => .ok (.returned (gen == received) (matchingSlots gen received),mem)
    | k :: tail => Machine.exec p policy fuel ⟨k.caller.proc, if gen == received then k.yes else k.no,
        restoreArgs k.caller.slots k.args (restoreParents k.parents (matchingSlots gen received))⟩ tail mem := by
  rcases d with ⟨⟨decl,⟨ssa,code,allocation⟩⟩,unwind,occupied⟩
  change code = matched at body
  subst body
  by_cases same : gen = received
  · subst received
    cases stack <;> simp [Machine.exec,Machine.advance,CheckedProc.code,matched,runOp,matchingSlots,readArg,liveAt,
       Vive.Core.IR.Cmp.eval,bind,Except.bind,pure,Except.pure] <;> rfl
  · have h : (gen == received) = false := beq_eq_false_iff_ne.mpr same
    cases stack <;> simp [Machine.exec,Machine.advance,CheckedProc.code,matched,runOp,matchingSlots,readArg,liveAt,
       Vive.Core.IR.Cmp.eval,h,bind,Except.bind,pure,Except.pure] <;> rfl

/-- The actual library comparison preserves the affine generation and chooses the
correct exit for every pair of words and arbitrary memory and allocation policy. -/
theorem receipt_generation (p : Checked) (d : CheckedProc) (body : d.code = matched)
    (policy : RunPolicy) (mem : Memory) (gen received : UInt64) :
    Machine.exec p policy 4 ⟨d,0,matchingSlots gen received⟩ [] mem =
    .ok (.returned (gen == received) (matchingSlots gen received),mem) :=
  match_exec p d body policy mem gen received [] 0

structure ReceiptMatcher (p : Checked) where
  proc : CheckedProc
  found : p.findProc? "matches" = some proc
  internal : proc.decl.foreignSymbol = none
  locals : VacantLocals proc 1
  compares : proc.code = matched

def receiptMatcher? (p : Checked) : Option (ReceiptMatcher p) :=
  match h : p.findProc? "matches" with
  | some d => do
    let ⟨body⟩ ← matchWitness d
    if closed : d.decl.foreignSymbol = none ∧ VacantLocals d 1 then
      return ⟨d,h,closed.1,closed.2,body⟩
    else none
  | none => none

/-- A real nested comparison resumes its original caller at the generation-selected
edge, with the original permit and received generation restored. -/
theorem ReceiptMatcher.resume {p : Checked} (g : ReceiptMatcher p)
    (policy : RunPolicy) (mem : Memory) (gen received : UInt64)
    (k : Machine.Continuation) (tail : List Machine.Continuation) (fuel : Nat) :
    let args : Slots := #[some (.record [.word gen]),some (.word received)]
    Machine.exec p policy (fuel+4) (Machine.frame g.proc args) (k::tail) mem =
      Machine.exec p policy fuel ⟨k.caller.proc, if gen == received then k.yes else k.no,
        restoreArgs k.caller.slots k.args (restoreParents k.parents (args ++ #[none]))⟩ tail mem := by
  dsimp only
  have entry : Machine.frame g.proc #[some (.record [.word gen]),some (.word received)] =
      ⟨g.proc,0,matchingSlots gen received⟩ := by
    unfold Machine.frame
    rw [entry_vacant_locals g.locals]
    rfl
  rw [entry]
  exact match_exec p g.proc g.compares policy mem gen received (k::tail) fuel

private def token (g : UInt64) : Value := .record [.record [.word g]]
private def renewIn (view : Value) (g : UInt64) : Slots :=
  #[some view,some (token g),none,none,none]
private def renewOut (view : Value) (g : UInt64) : Slots :=
  if g < 18446744073709551615 then #[some view,none,some (token (g+1)),none,none]
  else #[some view,none,none,none,some (.word g)]

/-- A completed identity advances exactly once or retires, including at UINT64_MAX.
Both exits preserve the exact incoming descriptor and arbitrary machine memory. -/
theorem recycle_generation (p : Checked) (d : CheckedProc) (body : d.code = renewed)
    (policy : RunPolicy) (mem : Memory) (view : Value) (g : UInt64) :
    Machine.exec p policy 7 ⟨d,0,renewIn view g⟩ [] mem =
    .ok (.returned (decide (g < 18446744073709551615)) (renewOut view g), mem) := by
  rcases d with ⟨⟨decl,⟨ssa,code,allocation⟩⟩,unwind,occupied⟩
  change code = renewed at body
  subst body
  by_cases room : g < 18446744073709551615 <;>
    simp [Machine.exec,Machine.advance,CheckedProc.code,renewed,runOp,renewIn,renewOut,token,readArg,liveAt,
       Vive.Core.IR.Cmp.eval,Vive.Core.IR.Bin.eval,room,bind,Except.bind,pure,Except.pure] <;> rfl

/-- Map each public receipt procedure to the type of operation it consumes
and to the type it returns after success. Refusal must retain the incoming state. -/
private def stateTy : Option Reactor.Waiting → Ty
  | some .target => .named "Read" [.named "Submitted" []]
  | some .both => .named "Read" [.named "Both" []]
  | some .targetAfterAck => .named "Read" [.named "AfterAck" []]
  | some .ackAfterTarget => .named "LateAck" []
  | none => .named "Settled" []

private def agrees (p : Checked) (entry : String) (before : Reactor.Waiting) (packet : Io.Packet) : Bool := Id.run do
  let some f := p.findProc? entry | return false
  let some event := Reactor.handle before packet | return false
  let t := f.decl
  let receipt := Ty.named "Receipt" [.named (if Reactor.kind packet == .target then "Target" else "Ack") []]
  let takes := t.args.filter fun a => a.ty == stateTy (some before) && a.loanFrom == some "slot"
  let gives := t.args.filter fun a => a.ty == stateTy event.remaining && a.loanFrom == some "slot"
  let notices := t.args.filter fun a => a.ty == receipt && a.loanFrom == some "slot"
  let backing := t.args.filter fun a => a.ty == .buf .word
  let [arg] := takes | return false
  let [result] := gives | return false
  let [notice] := notices | return false
  return !t.isPrivate && arg.live && !t.liveOnExit true arg && t.liveOnExit false arg &&
    !result.live && t.liveOnExit true result && !t.liveOnExit false result &&
    notice.live && !t.liveOnExit true notice && !t.liveOnExit false notice &&
    (if Reactor.kind packet == .target then
        match backing with
        | [b] => !b.live && t.liveOnExit true b && !t.liveOnExit false b
        | _ => false
      else backing.isEmpty)

#guard checked.any fun p =>
  agrees p "acknowledge" .both .cancelAck &&
  agrees p "late_ack" .ackAfterTarget .cancelAck &&
  agrees p "target_first" .both (.target (.read 1)) &&
  agrees p "target_alone" .target (.target (.read 1)) &&
  agrees p "target_after_ack" .targetAfterAck (.target (.read 1))

/-- Any routed receipt with another still outstanding preserves the installed
identity and rejects slot admission. Only a target drops the device grant. -/
theorem remaining_rights {t after : Reactor.Table n top} {w : Io.Wire} {r : Reactor.Route n top}
    {effect : Reactor.Effect} {wait : Reactor.Waiting}
    (routed : Reactor.route? t w = some r) (more : r.delivery.remaining = some wait)
    (accepted : Reactor.deliver? t w = some (effect,after)) (replacement : Vive.Memory.Span) :
    Arena.lookup after.registry r.key = some r.span ∧
    Reactor.admit? after r.key.slot replacement = none ∧
    DeviceGrants.outstanding after r.key.slot =
      (if Reactor.kind r.packet = .target then none else DeviceGrants.outstanding t r.key.slot) := by
  obtain ⟨present, _, noReuse⟩ := Reactor.more_receipts_keep_slot routed more accepted replacement
  refine ⟨present,noReuse,?_⟩
  simpa using DeviceGrants.receipt_slots routed accepted r.key.slot

/-- With one slot and a single uint64 wire tag, the reactor reserves one bit
for receipt kind. The source protocol's separate words have a larger generation space. -/
theorem one_slot_wire_budget (top : Nat) : Reactor.FitsWire 1 top ↔ top < 2^63 := by
  simp only [Reactor.FitsWire, Nat.mul_one]
  omega

end Vive.Core.OwnedRead
#print axioms Vive.Core.OwnedRead.receipt_generation
#print axioms Vive.Core.OwnedRead.recycle_generation
#print axioms Vive.Core.OwnedRead.remaining_rights
#print axioms Vive.Core.OwnedRead.one_slot_wire_budget
