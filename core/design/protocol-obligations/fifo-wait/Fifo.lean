import Vive.Compiler.Load
import Vive.Compiler.Scheduler
import Vive.Runtime.Observation
import Vive.Deadlock

namespace ClosedFifo
open Vive Language Standard

private def setWord (v : UInt64) : Instr Op Cut := .prim (.inl (.system (.set 0 (.lit v)))) 1 1

structure WaitPrefix (image : Image Op Cut) (main : Nat) (v : UInt64) : Prop where
  initWord : fetch image main 0 = some (setWord v)
  receive : ∃ yes no, fetch image main 1 = some (.prim (.inl (.recvWord true 0)) yes no)

private def recognize (image : Image Op Cut) (main : Nat) : Option ((v : UInt64) × PLift (WaitPrefix image main v)) :=
  match a : fetch image main 0, b : fetch image main 1 with
  | some (.prim (.inl (.system (.set 0 (.lit v)))) 1 1),
    some (.prim (.inl (.recvWord true 0)) yes no) => some ⟨v,⟨⟨a,yes,no,b⟩⟩⟩
  | _,_ => none

private def admitsWait (source : String) : Bool := (do
  let p ← (Compiler.fromSource source >>= Compiler.Scheduler.project)
  let e ← Model.Scheduler.checkExecutable p
  return e.mainId == 0 && e.grants.slots == 1 && e.grants.ends == Channel.Rights.both &&
    !e.grants.publication && !e.grants.transaction && (recognize p.image e.mainId).isSome).toOption.getD false

#guard admitsWait (include_str "receive-first.vive")
#guard !admitsWait (include_str "send-first.vive")

private def grants : Vive.Runtime.Service.Grants := ⟨1,.both,false,false⟩
private def afterSet (v : UInt64) : Local :=
  ((System.putWord (System.initial 1) 0 v, {owned := .both}), none, none)
/-- A checked image beginning with the observed instructions enters the receive
    and has the same worker, queue and program counter after every reliable poll. -/
theorem waits (cert : WaitPrefix image main v) (id : Nat) (first : Turn Event)
    (polls : List (Turn Event)) (reliable : ∀ t ∈ polls, t.env.1.2 = true) :
    run (runtime 1 ticket) image (.active main 0 (grants.initial id)) grants.shared (first::polls) =
      some (.active main 1 (afterSet v),grants.shared) := by
  have start : step (runtime 1 ticket) image first
      (.active main 0 (grants.initial id)) grants.shared = some (.active main 1 (afterSet v),grants.shared) := by
    simp only [step,cert.initWord,Option.bind_some]
    rfl
  obtain ⟨yes,no,rx⟩ := cert.receive
  have fixedPoint (t : Turn Event) (ok : t.env.1.2 = true) : step (runtime 1 ticket) image t
      (.active main 1 (afterSet v)) grants.shared = some (.active main 1 (afterSet v),grants.shared) := by
    rcases t with ⟨path,branch,⟨⟨alloc,io⟩,pub,txn⟩⟩
    change io = true at ok
    subst io
    simp only [step,rx,Option.bind_some]
    rfl
  have tail : run (runtime 1 ticket) image (.active main 1 (afterSet v)) grants.shared polls =
      some (.active main 1 (afterSet v),grants.shared) := by
    induction polls with
    | nil => rfl
    | cons t rest ih =>
      simpa [run,fixedPoint t (reliable t List.mem_cons_self)] using
        ih (fun t h => reliable t (List.mem_cons_of_mem _ h))
  simpa [run,start] using tail

/-- In the existing capacity-one single-producer/single-consumer model one
    task can legally own both ends. The order alone decides this example. -/
private def network (v : UInt64) (receiveFirst : Bool) : Deadlock.Network 1 1 :=
  let tx : Deadlock.Cmd 1 := .send 0 (.word v)
  let rx : Deadlock.Cmd 1 := .recv 0 .word
  ⟨fun _ => 0,fun _ => 0,fun _ => .word,fun _ => if receiveFirst then [rx,tx] else [tx,rx]⟩

theorem endpoint_policy (v : UInt64) : Deadlock.typed (network v true) = true ∧
    Deadlock.infer (network v true) = none ∧ Deadlock.infer (network v false) = some [0,0] :=
  ⟨rfl,rfl,rfl⟩

/-- Project the two consecutive blocking operations from the checked image.
    The host grant, destination slot and success edges must match this closed profile. -/
private def policyOf (source : String) : Option (Bool × Bool) := do
  let checked ← ((Compiler.fromSource source >>= Compiler.Scheduler.project)).toOption
  let entry ← (Model.Scheduler.checkExecutable checked).toOption
  guard (entry.grants.slots == 1 && entry.grants.ends == Channel.Rights.both &&
    !entry.grants.publication && !entry.grants.transaction)
  let .prim (.inl (.system (.set 0 (.lit v)))) 1 1 ← fetch checked.image entry.mainId 0 | none
  let first ← fetch checked.image entry.mainId 1
  let second ← fetch checked.image entry.mainId 2
  let rxFirst ← match first, second with
    | .prim (.inl (.recvWord true 0)) 2 _, .prim (.inl (.sendWord true 0)) 3 _ => some true
    | .prim (.inl (.sendWord true 0)) 2 _, .prim (.inl (.recvWord true 0)) 3 _ => some false
    | _,_ => none
  let .prim (.inl (.channel (.close .tx))) 4 4 ← fetch checked.image entry.mainId 3 | none
  let .prim (.inl (.channel (.close .rx))) 5 5 ← fetch checked.image entry.mainId 4 | none
  let .ret true ← fetch checked.image entry.mainId 5 | none
  let p := network v rxFirst
  return (Deadlock.typed p, (Deadlock.infer p).isSome)

#guard policyOf (include_str "receive-first.vive") == some (true,false)
#guard policyOf (include_str "send-first.vive") == some (true,true)

end ClosedFifo

#print axioms ClosedFifo.waits
#print axioms ClosedFifo.endpoint_policy
