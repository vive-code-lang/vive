-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Driver
import Vive.Compiler.Service.Profiles

/-! Run a C worker on all launches by splitting only the flags and
bank denial queried by its next physical label. -/
namespace Vive.Compiler.Service.Worker
open Launch
open C.Service.Body (Effect Driver)
open Runtime.Service (RunOptions)
open Domain (Refines)

def questions : Effect α → List Test
  | .fixed _ => []
  | .branch _ => [.flag .branch]
  | .allocate none _ => [.flag .allocation]
  | .allocate (some k) _ => [.flag .allocation,.deny (k.1.toNat,k.2.toNat)]
  | .channel _ => [.flag .channelIO]
  | .cancel _ => [.flag .cancel]
  | .submit _ => [.flag .deliver,.flag .ack]

theorem same (e : Effect α) (s : Domain) (ready : Ready s (questions e)) (has : s.has cfg) :
    e.run cfg = e.run s.value := by
  cases e
  case fixed => rfl
  case branch f => exact congrArg f (ready _ (.head _) cfg has)
  case channel f => exact congrArg f (ready _ (.head _) cfg has)
  case cancel f => exact congrArg f (ready _ (.head _) cfg has)
  case submit f =>
    have x : cfg.deliver = s.value.deliver := ready _ (.head _) cfg has
    have y : cfg.ack = s.value.ack := ready _ (.tail _ (.head _)) cfg has
    simp only [Effect.run,x,y]
  case allocate key f =>
    cases key with
    | none =>
      have a : cfg.allocation = s.value.allocation := ready _ (.head _) cfg has
      simp only [Effect.run,C.Service.Body.admits,a,Option.all]
    | some k =>
      obtain ⟨bank,epoch⟩ := k
      have a : cfg.allocation = s.value.allocation := ready _ (.head _) cfg has
      have d : (cfg.deny == some (bank.toNat,epoch.toNat)) = (s.value.deny == some (bank.toNat,epoch.toNat)) :=
        ready _ (.tail _ (.head _)) cfg has
      simp only [Effect.run,C.Service.Body.admits,Option.all,a,bne,d]

/-- A driver can establish that the rest of the execution stays at the
    same state throughout the current launch domain. -/
abbrev QuietReader (d : Driver α) := (s : Domain) → (x : α) →
  Option (PLift (∀ cfg, s.has cfg → ∀ tick fuel, d.walk cfg tick fuel (some x) = some x))

private def loop (D : Driver α) (quiet : QuietReader D) (done : Continue domain f goal)
    (tick fuel : Nat) (at_ : Option α) (s : Domain) (sub : Refines s domain)
    (valid : ∀ cfg, s.has cfg → f cfg = D.walk cfg tick fuel at_) : Build s goal :=
  match fuel,at_ with
  | k+1,some x =>
    match h : D.next tick x with
    | none => done s (some x) sub (fun c ok => by simpa only [Driver.walk,h] using valid c ok)
    | some op =>
      resolve s (questions op) fun t smaller known =>
        have refined : Refines t domain := fun c ok => sub c (smaller c ok)
        match quiet t x with
        | some stay => done t (some x) refined (fun c ok =>
            (valid c (smaller c ok)).trans (stay.down c ok _ _))
        | none => loop D quiet done (tick+1) k (op.run t.value) t refined
            (fun c ok => by simpa only [Driver.walk,h,same op t known ok] using valid c (smaller c ok))
  | 0,x => done s x sub (fun c ok => by simpa only [Driver.walk] using valid c ok)
  | _+1,none => done s none sub valid

def choices {d : Driver α} (quiet : QuietReader d) (input : C.Service.Inputs) (n : Nat) (scope : Domain)
    (done : Continue scope (fun cfg => d.walk cfg 0 n (d.start input)) goal) : Build scope goal :=
  loop d quiet done 0 n (d.start input) scope (fun _ h => h) (fun _ _ => rfl)

end Vive.Compiler.Service.Worker
