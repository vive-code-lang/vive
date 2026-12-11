-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Driver
import Vive.Compiler.Service.Query

/-! Run a C worker on all launches by splitting only the flags and
bank denial queried by its next physical label. -/
namespace Vive.Compiler.Service.Worker
open Launch
open C.Service.Body (Effect Driver)
open Runtime.Service (RunOptions)
open Domain (Refines)

@[inline] private def query : Effect α → Query
  | .fixed _ => .fixed
  | .branch _ => .branch
  | .allocate none _ => .allocator
  | .allocate (some k) _ => .bank (k.1.toNat,k.2.toNat)
  | .channel _ => .channel
  | .cancel _ => .cancel
  | .submit _ => .submit

def questions (e : Effect α) := (query e).tests

theorem same (e : Effect α) (s : Domain) (ready : Ready s (questions e)) (has : s.has cfg) :
    e.run cfg = e.run s.value := by
  have h : (query e).read cfg = (query e).read s.value := Query.answer ready has
  cases e with
  | fixed => rfl
  | branch f | channel f | cancel f => exact congrArg f (List.cons.inj h).1
  | submit f =>
    change [cfg.deliver,cfg.ack] = [s.value.deliver,s.value.ack] at h
    simp only [List.cons.injEq,and_true] at h
    simp only [Effect.run,h.1,h.2]
  | allocate k f =>
    cases k with
    | none =>
      have ok : cfg.allocation = s.value.allocation := (List.cons.inj h).1
      simp only [Effect.run,C.Service.Body.admits,Option.all,ok]
    | some k =>
      obtain ⟨i,j⟩ := k
      have eq := congrArg Bool.not (Query.bank_agrees h).2
      simp only [Effect.run,C.Service.Body.admits,Option.all,bne]
      exact congrArg f (by simpa only [Bool.not_or,Bool.not_not] using eq)

/-- Given the selected transition, check whether every turn stays at
    this state throughout the launch domain. -/
abbrev StationaryReader (d : Driver α) := (s : Domain) → (x : α) → (tick : Nat) → (next : Option α) →
  Fixed s (fun cfg => d.walk cfg tick 1 (some x)) next →
  Option (PLift (∀ cfg, s.has cfg → ∀ i, d.walk cfg i 1 (some x) = some x))

private theorem stays {d : Driver α} (one : ∀ i, d.walk cfg i 1 (some x) = some x) :
    d.walk cfg i n (some x) = some x := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have seen := one i
    cases hit : d.next i x with
    | none => simp only [Driver.walk,hit]
    | some op =>
      have same : op.run cfg = some x := by simpa only [Driver.walk,hit] using seen
      simpa only [Driver.walk,hit,same] using ih (i := i+1)

private def loop (D : Driver α) (stationary : StationaryReader D) (done : Continue domain f goal)
    (tick fuel : Nat) (at_ : Option α) (s : Domain) (sub : Refines s domain)
    (valid : ∀ cfg, s.has cfg → f cfg = D.walk cfg tick fuel at_) : Build s goal :=
  match fuel,at_ with
  | k+1,some x =>
    match h : D.next tick x with
    | none => done s (some x) sub (fun c ok => by simpa only [Driver.walk,h] using valid c ok)
    | some op =>
      resolve s (questions op) fun t smaller known =>
        have refined : Refines t domain := fun c ok => sub c (smaller c ok)
        let step := op.run t.value
        have proved : Fixed t (fun cfg => D.walk cfg tick 1 (some x)) step :=
          fun c ok => by simpa only [Driver.walk,h] using same op t known ok
        match stationary t x tick step proved with
        | some stay => done t (some x) refined (fun c ok =>
            (valid c (smaller c ok)).trans (stays (stay.down c ok)))
        | none => loop D stationary done (tick+1) k step t refined
            (fun c ok => by simpa only [Driver.walk,h,same op t known ok] using valid c (smaller c ok))
  | 0,x => done s x sub (fun c ok => by simpa only [Driver.walk] using valid c ok)
  | _+1,none => done s none sub valid

def choices {d : Driver α} (stationary : StationaryReader d) (input : C.Service.Inputs) (n : Nat) (scope : Domain)
    (done : Continue scope (fun cfg => d.walk cfg 0 n (d.start input)) goal) : Build scope goal :=
  loop d stationary done 0 n (d.start input) scope (fun _ h => h) (fun _ _ => rfl)

end Vive.Compiler.Service.Worker
