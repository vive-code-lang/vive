import Vive.Model.Scheduler
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Runtime.Observation

namespace FifoProgress
open Vive Language Standard

abbrev State := Machine Local Cut
abbrev Store := Shared 3
private abbrev rt := Standard.runtime 1 ticket

/-- A supported instruction observes at most one bit of the host turn. -/
inductive Input where
  | fixed | branch | allocation | io
  deriving DecidableEq

private def systemInput : System.Op → Input
  | .allocate .. | .grow .. | .views .. => .allocation
  | _ => .fixed

private def channelInput : Channel.Op → Input
  | .send .. | .recv .. => .io
  | _ => .fixed

private def input : Instr Op Cut → Option Input
  | .prim (.inl (.system op)) _ _ => some (systemInput op)
  | .prim (.inl (.channel op)) _ _ => some (channelInput op)
  | .prim (.inl (.sendWord ..)) _ _ | .prim (.inl (.recvWord ..)) _ _ => some .io
  | .branch _ _ => some .branch
  | .jump _ | .ret _ | .tail _ => some .fixed
  | _ => none

private def readBit : Input → Turn Event → Bool
  | .fixed, _ => false
  | .branch, t => t.branch
  | .allocation, t => t.env.1.1
  | .io, t => t.env.1.2

private def bits : Input → List Bool
  | .fixed => [false]
  | _ => [false,true]

private def turn (v : Bool) : Turn Event := ⟨[],v,(v,v),0,{}⟩

private theorem read_mem (k : Input) (t : Turn Event) : readBit k t ∈ bits k := by
  cases k <;> simp [bits,readBit] <;> cases t.branch <;> cases t.env.1.1 <;> cases t.env.1.2 <;> simp

/-- Both representatives run the original interpreter. Unobserved parts of the turn
    include the scheduler path and arbitrary publication and protocol inputs. -/
private theorem representative (i : Instr Op Cut) (k : Input) (h : input i = some k)
    (t : Turn Event) (f pc : Nat) (x : Local) (g : Store) :
    dispatch rt (turn (readBit k t)) f pc x g i = dispatch rt t f pc x g i := by
  rcases t with ⟨path,branch,⟨⟨alloc,io⟩,pub,txn⟩⟩
  cases i with
  | step op yes no =>
    cases op with
    | inl op =>
      cases op with
      | system op => cases op <;> simp [input,systemInput] at h <;> subst k <;> rfl
      | channel op => cases op <;> simp [input,channelInput] at h <;> subst k <;> rfl
      | sendWord | recvWord => simp [input] at h; subst k; rfl
    | inr op => simp [input] at h
  | jump dest => simp [input] at h; subst k; rfl
  | branch yes no => simp [input] at h; subst k; rfl
  | ret ok => simp [input] at h; subst k; rfl
  | tail callee => simp [input] at h; subst k; rfl
  | call => simp [input] at h
  | fork => simp [input] at h

/-- All supported host turns must return within the bound. An unsupported
    operation or an exhausted bound yields no certificate. -/
def finishes (p : Image Op Cut) : Nat → State → Store → Bool
  | _, .returned _ _, _ => true
  | 0, _, _ => false
  | n+1, .active f pc x, g => (fetch p f pc).any fun i => (input i).any fun k =>
      (bits k).all fun v => (dispatch rt (turn v) f pc x g i).any fun (s,h) => finishes p n s h
  | _, _, _ => false

private theorem of_any {o : Option α} {test : α → Bool} (h : o.any test = true) :
    ∃ x, o = some x ∧ test x = true := by cases o <;> simp_all

private theorem next {p : Image Op Cut} {n f pc : Nat} {x : Local} {g : Store}
    (h : finishes p (n+1) (.active f pc x) g = true) (t : Turn Event) :
    ∃ s g', step rt p t (.active f pc x) g = some (s,g') ∧ finishes p n s g' = true := by
  change (fetch p f pc).any _ = true at h
  obtain ⟨i,hi,cert⟩ := of_any h
  obtain ⟨k,hk,allBits⟩ := of_any cert
  have bit := List.all_eq_true.mp allBits (readBit k t) (read_mem k t)
  obtain ⟨⟨s,g'⟩,taken,more⟩ := of_any bit
  refine ⟨s,g',?_,more⟩
  simpa [step,hi,representative i k hk t f pc x g] using taken

private theorem returned_run (p : Image Op Cut) (ok : Bool) (x : Local) (g : Store)
    (ts : List (Turn Event)) : run rt p (.returned ok x) g ts = some (.returned ok x,g) := by
  induction ts with
  | nil => rfl
  | cons t rest ih => simpa [run,step] using ih

/-- The bound counts actual Core turns. Every longer list has a returned machine
    and its actual store, for every allocation, I/O and branch choice. -/
theorem finishes_sound {p : Image Op Cut} {s : State} {g : Store} {n : Nat}
    (cert : finishes p n s g = true) (ts : List (Turn Event)) (enough : n ≤ ts.length) :
    ∃ ok x h, run rt p s g ts = some (.returned ok x,h) := by
  induction n generalizing s g ts with
  | zero =>
    cases s with
    | returned ok x => exact ⟨ok,x,g,returned_run p ok x g ts⟩
    | _ => contradiction
  | succ n ih =>
    cases s with
    | returned ok x => exact ⟨ok,x,g,returned_run p ok x g ts⟩
    | active f pc x =>
      cases ts with
      | nil => simp at enough
      | cons t rest =>
        obtain ⟨s,g',stepH,cert'⟩ := next cert t
        have tail : n ≤ rest.length := by simpa using enough
        simpa [run,stepH] using ih cert' rest tail
    | _ => contradiction

private def waited : Option (Effect Local Store) → Bool
  | some .wait => true
  | _ => false

private theorem waited_eq {e : Option (Effect Local Store)} (h : waited e = true) :
    e = some .wait := by cases e with
  | none => contradiction
  | some effect => cases effect <;> first | rfl | contradiction

/-- Detect an actual blocking FIFO instruction under reliable I/O. -/
def waiting (p : Image Op Cut) : State → Store → Bool
  | .active f pc x, g => (fetch p f pc).any fun i => match i with
      | .prim op yes no => input (.prim op yes no) == some .io &&
          waited ((rt.prim op x g (turn true).env))
      | _ => false
  | _, _ => false

private theorem wait_step {p : Image Op Cut} {s : State} {g : Store}
    (h : waiting p s g = true) (t : Turn Event) (io : t.env.1.2 = true) :
    step rt p t s g = some (s,g) := by
  cases s with
  | active f pc x =>
    obtain ⟨i,hi,parked⟩ := of_any h
    cases i with
    | step op yes no =>
      have both := Bool.and_eq_true_iff.mp parked
      have k : input (.prim op yes no) = some .io := by simpa using both.1
      have raw := waited_eq both.2
      simp only [step,hi,Option.bind_some]
      change dispatch rt t f pc x g (.prim op yes no) = some (.active f pc x,g)
      rw [← representative (.prim op yes no) .io k t f pc x g]
      simp [readBit,io,dispatch,raw]
    | _ => contradiction
  | _ => contradiction

theorem waiting_forever {p : Image Op Cut} {s : State} {g : Store}
    (h : waiting p s g = true) (ts : List (Turn Event))
    (reliable : ∀ t ∈ ts, t.env.1.2 = true) :
    run rt p s g ts = some (s,g) := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    simpa [run,wait_step h t (reliable t List.mem_cons_self)] using
      ih (fun e mem => reliable e (List.mem_cons_of_mem _ mem))

/-- A counterexample carries directions for real host turns and the blocked instruction. -/
structure Witness where
  choices : List Bool
  proc : Nat
  pc : Nat
  deriving Repr, DecidableEq

private def Witness.prepend (v : Bool) (w : Witness) : Witness :=
  {w with choices := v :: w.choices}

def findWait (p : Image Op Cut) : Nat → State → Store → Option Witness
  | n, .active f pc x, g =>
    if waiting p (.active f pc x) g then some ⟨[],f,pc⟩ else
      match n with
      | 0 => none
      | n+1 => do
        let i ← fetch p f pc
        let k ← input i
        (bits k).findSome? fun v => do
          let (s,h) ← dispatch rt (turn v) f pc x g i
          return (← findWait p n s h).prepend v
  | _, _, _ => none

/-- Every reported path replays on the original machine to the reported PC
    and a state unchanged by every subsequent reliable FIFO turn. -/
theorem findWait_sound {p : Image Op Cut} {n : Nat} {s : State} {g : Store} {w : Witness}
    (found : findWait p n s g = some w) :
    ∃ x h, run rt p s g (w.choices.map turn) = some (.active w.proc w.pc x,h) ∧
      waiting p (.active w.proc w.pc x) h = true := by
  induction n generalizing s g w with
  | zero =>
    cases s with
    | active f pc x =>
      cases wait : waiting p (.active f pc x) g <;> simp [findWait,wait] at found
      subst w; exact ⟨x,g,rfl,wait⟩
    | _ => contradiction
  | succ n ih =>
    cases s with
    | active f pc x =>
      cases wait : waiting p (.active f pc x) g with
      | true =>
        simp [findWait,wait] at found
        subst w; exact ⟨x,g,rfl,wait⟩
      | false =>
        cases hi : fetch p f pc with
        | none => simp [findWait,wait,hi] at found
        | some i =>
          cases hk : input i with
          | none => simp [findWait,wait,hi,hk] at found
          | some k =>
            simp [findWait,wait,hi,hk] at found
            obtain ⟨v,_,child⟩ := List.exists_of_findSome?_eq_some found
            cases adv : dispatch rt (turn v) f pc x g i with
            | none => simp [adv] at child
            | some pair =>
              rcases pair with ⟨s',g'⟩
              cases tail : findWait p n s' g' with
              | none => simp [adv,tail] at child
              | some w' =>
                simp [adv,tail] at child
                subst w
                obtain ⟨x',h,ran,park⟩ := ih tail
                exact ⟨x',h,by simpa [Witness.prepend,run,step,hi,adv] using ran,park⟩
    | _ => contradiction

inductive Verdict where
  | bounded
  | wait (w : Witness)
  | inconclusive
  deriving Repr, DecidableEq

private def inspect (p : Image Op Cut) (n : Nat) (s : State) (g : Store) : Verdict :=
  if finishes p n s g then .bounded else
    match findWait p n s g with
    | some w => .wait w
    | none => .inconclusive

/-- Host identity has no effect on initial state when the program has no
    transaction grant. This lets the source check run once on a formal ID. -/
theorem initial_irrelevant (a : Vive.Runtime.Service.Grants) (noTxn : a.transaction = false) (i j : Nat) :
    a.initial i = a.initial j := by
  cases a with
  | mk slots ends publication transaction =>
    cases transaction <;> first | rfl | contradiction

def check (p : Vive.Model.Scheduler.Checked) (e : Vive.Model.Scheduler.Executable p) (n : Nat) : Verdict :=
  if e.grants.transaction then .inconclusive
  else inspect p.image n (.active e.mainId 0 (e.initial 0)) e.shared

theorem checked_bound {p : Vive.Model.Scheduler.Checked} {e : Vive.Model.Scheduler.Executable p} {n : Nat}
    (accepted : check p e n = .bounded) (id : Nat) (ts : List (Turn Event)) (enough : n ≤ ts.length) :
    ∃ ok x h, run rt p.image (.active e.mainId 0 (e.initial id)) e.shared ts =
      some (.returned ok x,h) := by
  cases absent : e.grants.transaction with
  | true => simp [check,absent] at accepted
  | false =>
    cases cert : finishes p.image n (.active e.mainId 0 (e.initial 0)) e.shared with
    | false =>
      cases witness : findWait p.image n (.active e.mainId 0 (e.initial 0)) e.shared <;>
        simp [check,inspect,absent,cert,witness] at accepted
    | true =>
      have eq : e.initial id = e.initial 0 := initial_irrelevant e.grants absent id 0
      rw [eq]
      exact finishes_sound cert ts enough

theorem checked_wait {p : Vive.Model.Scheduler.Checked} {e : Vive.Model.Scheduler.Executable p} {n : Nat} {w : Witness}
    (found : check p e n = .wait w) (id : Nat) :
    ∃ x h, run rt p.image (.active e.mainId 0 (e.initial id)) e.shared (w.choices.map turn) =
      some (.active w.proc w.pc x,h) ∧ ∀ ts : List (Turn Event), (∀ t ∈ ts, t.env.1.2 = true) →
      run rt p.image (.active w.proc w.pc x) h ts = some (.active w.proc w.pc x,h) := by
  cases absent : e.grants.transaction with
  | true => simp [check,absent] at found
  | false =>
    cases cert : finishes p.image n (.active e.mainId 0 (e.initial 0)) e.shared with
    | true => simp [check,inspect,absent,cert] at found
    | false =>
      cases witness : findWait p.image n (.active e.mainId 0 (e.initial 0)) e.shared with
      | none => simp [check,inspect,absent,cert,witness] at found
      | some w' =>
        simp [check,inspect,absent,cert,witness] at found
        subst w
        obtain ⟨x,h,ran,park⟩ := findWait_sound witness
        have eq : e.initial id = e.initial 0 := initial_irrelevant e.grants absent id 0
        exact ⟨x,h,by simpa [eq] using ran,waiting_forever park⟩

end FifoProgress

#print axioms FifoProgress.finishes_sound
#print axioms FifoProgress.waiting_forever
#print axioms FifoProgress.findWait_sound
#print axioms FifoProgress.checked_bound
#print axioms FifoProgress.checked_wait

