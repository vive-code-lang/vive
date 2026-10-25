import Colang.Universality

/-!
A finite two-counter machine reaches its halt exactly when a compiled Colang
program faults on an out-of-bounds stack access. A total executable checker deciding
absence of raw faults could therefore decide two-counter machine halting.

The external undecidability result is Dudenhefner, *Certified Decision
Procedures for Two-Counter Machines*, FSCD 2022, Definition 2 and Theorem 6,
https://doi.org/10.4230/LIPIcs.FSCD.2022.16. This file proves the reduction.
The published impossibility theorem concerns effective algorithms.
-/
namespace Colang.ComputabilityLimit

open Universality

private theorem after_stopped (g : Graph r n) (c : Config r n) (stopped : c.pc = none)
    (k : Nat) : (after g c k).pc = none := by
  induction k with
  | zero => exact stopped
  | succ k ih => simpa [after, tick, stopped] using ih

namespace CM2

/-- Both counters start with the values supplied as input to the decision problem. -/
structure State where
  pc : Nat
  regs : Fin 2 → Nat

inductive Op where
  | inc (reg : Fin 2)
  | dec (reg : Fin 2) (jump : Nat)

abbrev Program := List Op

/-- A failed decrement falls through. A successful decrement jumps. Running
    past the instruction list halts, even when the jump was far past its end. -/
def step (p : Program) (s : State) : Option State :=
  let set (r : Fin 2) (v : Nat) := fun i => if i = r then v else s.regs i
  match p[s.pc]? with
  | none => none
  | some (.inc r) => some ⟨s.pc + 1, set r (s.regs r + 1)⟩
  | some (.dec r j) =>
    match s.regs r with
    | 0 => some ⟨s.pc + 1, s.regs⟩
    | k + 1 => some ⟨j, set r k⟩

/-- Finite detection of a halt. Fuel zero observes only the initial state. -/
def run (p : Program) (s : State) : Nat → Option State
  | 0 => some s
  | k + 1 => (step p s).bind (fun next => run p next k)

def Halts (p : Program) (s : State) : Prop := ∃ k, run p s k = none

private def label (p : Program) (i : Nat) : Fin (p.length + 1) :=
  ⟨min i p.length, by omega⟩

/-- Reserve the last graph label for every possible out-of-range jump. -/
def graph (p : Program) : Graph 2 (p.length + 1) := fun pc =>
  match p[pc.val]? with
  | none => .halt
  | some (.inc r) => .inc r (label p (pc.val + 1))
  | some (.dec r j) => .dec r (label p (pc.val + 1)) (label p j)

def config (p : Program) (s : State) : Config 2 (p.length + 1) :=
  ⟨some (label p s.pc), s.regs⟩

private theorem fetch_label (p : Program) (i : Nat) : p[(label p i).val]? = p[i]? := by
  by_cases h : i < p.length
  · simp [label, Nat.min_eq_left (Nat.le_of_lt h)]
  · simp [label, Nat.min_eq_right (by omega : p.length ≤ i),
      List.getElem?_eq_none (by omega : p.length ≤ i)]

private theorem tick_config (p : Program) (s : State) :
    match step p s with
    | none => (tick (graph p) (config p s)).pc = none
    | some t => tick (graph p) (config p s) = config p t := by
  unfold step tick config graph
  simp only [fetch_label]
  cases fetch : p[s.pc]? with
  | none => rfl
  | some op =>
    have bound : s.pc < p.length := by
      apply Nat.lt_of_not_ge
      intro outside
      rw [List.getElem?_eq_none outside] at fetch
      contradiction
    have same : (label p s.pc).val = s.pc := Nat.min_eq_left (by omega)
    cases op with
    | inc r => simp [same] <;> rfl
    | dec r j => cases h : s.regs r <;> simp [h, same] <;> rfl

theorem prefixes (p : Program) (s : State) (k : Nat) :
    run p s k = none ↔ (after (graph p) (config p s) k).pc = none := by
  induction k generalizing s with
  | zero => simp [run, after, config]
  | succ k ih =>
    rw [run, after]
    have sim := tick_config p s
    cases move : step p s with
    | none =>
      simp [move] at sim
      simp [after_stopped _ _ sim]
    | some t =>
      simp [move] at sim
      simpa [sim] using ih t

end CM2

/-- Faulting compilation and an unbounded stack supply make every finite
    schedule witness exactly as many counter transitions as machine steps. -/
theorem fault_prefix (g : Graph r n) (c : Config r n) (live : c.pc ≠ none)
    (es : List (Language.Turn Unit)) :
    Language.run (runtime none) (Language.erase (compileWith g (badHalt r n)))
        (encode c) () es = none ↔ (after g c es.length).pc = none := by
  induction es generalizing c with
  | nil => simp [Language.run, after, live]
  | cons e es ih =>
    rw [Language.run, bad_step g c e live]
    cases next : (tick g c).pc with
    | none => simp [next, after, after_stopped _ _ next]
    | some pc =>
      simpa [next, after] using ih (tick g c) (by simp [next])

abbrev Image := Language.Image (StackOp 2) Empty
abbrev Start := Language.Machine (Stacks 2) Empty

def instanceOf (p : CM2.Program) (s : CM2.State) : Image × Start :=
  (Language.erase (compileWith (CM2.graph p) (badHalt 2 (p.length + 1))),
    encode (CM2.config p s))

/-- Each possible schedule of finite length completes without a raw fault. -/
def Safe (input : Image × Start) : Prop :=
  ∀ turns, Language.run (runtime none) input.1 input.2 () turns ≠ none

theorem fault_reachable_iff_halting (p : CM2.Program) (s : CM2.State) :
    (∃ es, Language.run (runtime none) (instanceOf p s).1 (instanceOf p s).2 () es = none) ↔
      CM2.Halts p s := by
  have live : (CM2.config p s).pc ≠ none := by simp [CM2.config]
  constructor
  · rintro ⟨es, fault⟩
    exact ⟨es.length, (CM2.prefixes p s es.length).2 ((fault_prefix _ _ live es).1 fault)⟩
  · rintro ⟨k, stop⟩
    let es := List.replicate k ({env := ()} : Language.Turn Unit)
    refine ⟨es, ?_⟩
    apply (fault_prefix _ _ live es).2
    simpa [es] using (CM2.prefixes p s k).1 stop

private abbrev trapImage (g : Graph r n) := Language.erase (compileWith g (badHalt r n))

private theorem run_returned (rt : Language.Runtime X Op Cut E G) (image : Language.Image Op Cut)
    (b : Bool) (x : X) (w : G) (es : List (Language.Turn E)) :
    Language.run rt image (.returned b x) w es = some (.returned b x, w) := by
  induction es with
  | nil => rfl
  | cons e es ih => simpa [Language.run, Language.step] using ih

private theorem oom_safe (g : Graph r n) (cap : Nat) (xs : Stacks r) (es : List (Language.Turn Unit)) :
    Language.run (runtime (some cap)) (trapImage g) (.active 0 n xs) () es ≠ none := by
  cases es with
  | nil => simp [Language.run]
  | cons e es => simp [Language.run, trapImage, bad_oom_step, run_returned]

/-- An earlier allocation failure can preempt the trap. It cannot introduce one. -/
private theorem finite_fault_implies_ideal (g : Graph r n) (c : Config r n) (live : c.pc ≠ none)
    (cap : Nat) (es : List (Language.Turn Unit))
    (fault : Language.run (runtime (some cap)) (trapImage g) (encode c) () es = none) :
    Language.run (runtime none) (trapImage g) (encode c) () es = none := by
  induction es generalizing c with
  | nil => contradiction
  | cons e es ih =>
    rw [Language.run] at fault ⊢
    rcases bad_step_or_oom g c cap e with same | oom
    · rw [same, bad_step g c e live] at fault
      rw [bad_step g c e live]
      cases next : (tick g c).pc with
      | none => simp [next]
      | some pc =>
        simp [next] at fault ⊢
        exact ih _ (by simp [next]) fault
    · rw [oom] at fault
      exact False.elim (oom_safe g cap _ es fault)

/-- A prefix that fits simulates every step, including the trapping instruction. -/
private theorem room_preserves_prefix (g : Graph r n) (c : Config r n) (live : c.pc ≠ none)
    (cap : Nat) (es : List (Language.Turn Unit)) (fit : ∀ i, c.regs i + es.length ≤ cap) :
    Language.run (runtime (some cap)) (trapImage g) (encode c) () es =
      Language.run (runtime none) (trapImage g) (encode c) () es := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih =>
    have room (i : Fin r) : c.regs i < cap := by
      have h := fit i
      simp only [List.length_cons] at h
      omega
    rw [Language.run, Language.run, bad_step_room g c cap e live room, bad_step g c e live]
    cases next : (tick g c).pc with
    | none => simp [next]
    | some pc =>
      simp [next]
      apply ih _ (by simp [next])
      intro i
      have := tick_bound g c i
      have := fit i
      simp only [List.length_cons] at *
      omega

/-- A raw fault occurs for some finite stack capacity fitting the input exactly
    when the source machine halts. The capacity can depend on the input and
    the witness schedule. This theorem concerns uniform checking across capacities. -/
theorem finite_fault_iff_halting (p : CM2.Program) (s : CM2.State) :
    (∃ (cap : Nat) (es : List (Language.Turn Unit)), (∀ i, s.regs i ≤ cap) ∧
      Language.run (runtime (some cap)) (instanceOf p s).1 (instanceOf p s).2 () es = none) ↔
      CM2.Halts p s := by
  have live : (CM2.config p s).pc ≠ none := by simp [CM2.config]
  constructor
  · rintro ⟨cap, es, _, fault⟩
    exact (fault_reachable_iff_halting p s).1 ⟨es, finite_fault_implies_ideal _ _ live cap es fault⟩
  · intro halts
    obtain ⟨es, fault⟩ := (fault_reachable_iff_halting p s).2 halts
    let cap := max (s.regs 0) (s.regs 1) + es.length
    have initial : ∀ i, s.regs i ≤ max (s.regs 0) (s.regs 1) :=
      Fin.cases (Nat.le_max_left _ _) (Fin.cases (Nat.le_max_right _ _) (fun i => i.elim0))
    refine ⟨cap, es, fun i => by have := initial i; dsimp [cap]; omega, ?_⟩
    exact (room_preserves_prefix _ _ live cap es (fun i => Nat.add_le_add_right (initial i) _)).trans fault

theorem safety_iff_nonhalting (p : CM2.Program) (s : CM2.State) :
    Safe (instanceOf p s) ↔ ¬ CM2.Halts p s := by
  constructor
  · intro safe halt
    obtain ⟨es, fault⟩ := (fault_reachable_iff_halting p s).2 halt
    exact safe es fault
  · intro runs es fault
    exact runs ((fault_reachable_iff_halting p s).1 ⟨es, fault⟩)

/-- This is an ordinary composition of executable functions for every executable
    checker. Classical decidability of a proposition supplies no such checker. -/
def decideNonhalting (check : Image × Start → Bool) (p : CM2.Program) (s : CM2.State) : Bool :=
  check (instanceOf p s)

theorem checker_decides_nonhalting (check : Image × Start → Bool)
    (exactCheck : ∀ input, check input = true ↔ Safe input) (p : CM2.Program) (s : CM2.State) :
    decideNonhalting check p s = true ↔ ¬ CM2.Halts p s :=
  (exactCheck _).trans (safety_iff_nonhalting p s)

/-- A computable checker would make the left-hand side of this equivalence a
    total algorithm for precisely Problem 5 in Dudenhefner. -/
theorem checker_decides_halting (check : Image × Start → Bool)
    (exactCheck : ∀ input, check input = true ↔ Safe input) (p : CM2.Program) (s : CM2.State) :
    (!(decideNonhalting check p s)) = true ↔ CM2.Halts p s := by
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  exact (not_congr (checker_decides_nonhalting check exactCheck p s)).trans Classical.not_not

end Colang.ComputabilityLimit
