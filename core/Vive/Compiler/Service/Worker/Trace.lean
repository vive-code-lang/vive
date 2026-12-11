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

/-- Distinguish a stationary state from a moving turn that is
    independent of the selector. Both checks cover every tick. -/
structure TickReader (d : Driver α) where
  equal : DecidableEq α
  stationary : (s : Domain) → (x : α) → (tick : Nat) → (next : Option α) →
    Fixed s (fun cfg => d.walk cfg tick 1 (some x)) next →
    Option (PLift (∀ cfg, s.has cfg → ∀ i, d.walk cfg i 1 (some x) = some x))
  independent : (x : α) → Option (PLift (∀ i j, d.next i x = d.next j x))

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

/-- Brent's cycle search saves one earlier value. Each time the
    interval expires, restart at the current value and double its
    duration. The caller proves what connects the two values. -/
structure Interval {α : Type} (seen : α → Nat → Prop) where
  origin : α
  duration : Nat
  elapsed : Nat
  valid : seen origin elapsed

def Interval.begin (origin : α) (ok : seen origin 0) : Interval seen :=
  ⟨origin,1,0,ok⟩

def Interval.advance {seen next : α → Nat → Prop} (saved : Interval seen) (now : α)
    (continued : next saved.origin (saved.elapsed+1)) (restart : next now 0) : Interval next :=
  if saved.elapsed+1 == saved.duration then ⟨now,2*saved.duration,0,restart⟩
  else ⟨saved.origin,saved.duration,saved.elapsed+1,continued⟩

/-- These transitions are identical for every launch and initial
    selector tick. Appending a suffix keeps its actual clock. -/
private structure Follows (d : Driver α) (scope : Domain) (now start : Option α) (length : Nat) : Prop where
  suffix : ∀ c, scope.has c → ∀ tick k, d.walk c tick (length+k) start = d.walk c (tick+length) k now
  earlier : ∀ c e, scope.has c → scope.has e → ∀ n < length, ∀ i j, d.walk c i n start = d.walk e j n start

private theorem Follows.refl : Follows d scope x x 0 := ⟨by simp,by simp⟩

private theorem Follows.append (prior : Follows d s (some x) start length) (sub : Refines t s)
    (same : ∀ j, d.next j x = some e) (step : Fixed t e.run next) : Follows d t next start (length+1) := by
  constructor
  · intro c hit tick k
    rw [show length+1+k = length+(k+1) by omega,prior.suffix c (sub c hit),Driver.walk,same]
    simp only [step c hit,Nat.add_assoc]
  · intro c e cIn eIn n before i j
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ before) with early | last
    · exact prior.earlier c e (sub c cIn) (sub e eIn) n early i j
    · subst n
      have reached (cfg) (ok : t.has cfg) (tick) : d.walk cfg tick length start = some x := by
        simpa only [Nat.add_zero,Driver.walk] using prior.suffix cfg (sub cfg ok) tick 0
      exact (reached c cIn i).trans (reached e eIn j).symm

/-- Whole periods leave the same state. The residual prefix is
    independent of the clock and of the launch within this domain. -/
private theorem Follows.skip (cycle : Follows d s now now length) (positive : 0 < length) (hit : s.has c) :
    d.walk c tick fuel now = d.walk s.value 0 (fuel%length) now := by
  have blocks (n i k) : d.walk c i (n*length+k) now = d.walk c (i+n*length) k now := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul,show n*length+length+k = length+(n*length+k) by omega,cycle.suffix c hit,ih]
      congr 1; omega
  have exact_ := blocks (fuel/length) tick (fuel%length)
  have size : fuel/length*length + fuel%length = fuel := by
    simpa [Nat.mul_comm] using Nat.div_add_mod fuel length
  rw [size] at exact_
  exact exact_.trans (cycle.earlier c s.value hit s.contains _ (Nat.mod_lt fuel positive) _ 0)

private def loop (D : Driver α) (read : TickReader D) (done : Continue domain f goal)
    (tick fuel : Nat) (at_ : Option α) (s : Domain) (sub : Refines s domain)
    (saved : Interval (Follows D s at_))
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
        have after (c) (ok : t.has c) : f c = D.walk c (tick+1) k step := by
          simpa only [Driver.walk,h,same op t known ok] using valid c (smaller c ok)
        match read.stationary t x tick step proved with
        | some stay => done t (some x) refined (fun c ok =>
            (valid c (smaller c ok)).trans (stays (stay.down c ok)))
        | none =>
          match read.independent x with
          | none => loop D read done (tick+1) k step t refined (.begin step .refl) after
          | some uniform =>
            have more : Follows D t step saved.origin (saved.elapsed+1) :=
              saved.valid.append smaller (fun j => (uniform.down j tick).trans h) (fun _ hit => same op t known hit)
            letI := read.equal
            if cycle : step = saved.origin then
              let length := saved.elapsed+1
              have repeat_ : Follows D t step step length := by simpa only [cycle] using more
              done t (D.walk t.value 0 (k%length) step) refined
                (fun c ok => (after c ok).trans (repeat_.skip (Nat.succ_pos _) ok))
            else
              loop D read done (tick+1) k step t refined (saved.advance step more .refl) after
  | 0,x => done s x sub (fun c ok => by simpa only [Driver.walk] using valid c ok)
  | _+1,none => done s none sub valid

def choices {d : Driver α} (read : TickReader d) (input : C.Service.Inputs) (n : Nat) (scope : Domain)
    (done : Continue scope (fun cfg => d.walk cfg 0 n (d.start input)) goal) : Build scope goal :=
  loop d read done 0 n (d.start input) scope (fun _ h => h) (.begin _ .refl) (fun _ _ => rfl)

end Vive.Compiler.Service.Worker
