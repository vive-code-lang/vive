import Std

/-!
A register machine has finitely many instructions and natural-valued counters.
An increment and either arm of a conditional decrement can jump backward.
The compiler in `Universality` represents a counter by a stack of unit cells.
-/
namespace Colang.Universality

inductive Instr (r n : Nat) where
  | inc (reg : Fin r) (next : Fin n)
  | dec (reg : Fin r) (zero nonzero : Fin n)
  | halt
  deriving DecidableEq, Repr

abbrev Graph (r n : Nat) := Fin n → Instr r n
abbrev Regs (r : Nat) := Fin r → Nat

structure Config (r n : Nat) where
  pc : Option (Fin n)
  regs : Regs r

def put (old : Fin r → α) (i : Fin r) (v : α) (j : Fin r) := if j = i then v else old j

def tick (g : Graph r n) (c : Config r n) : Config r n :=
  match c.pc with
  | none => c
  | some pc => match g pc with
    | .halt => ⟨none, c.regs⟩
    | .inc i next => ⟨some next, put c.regs i (c.regs i + 1)⟩
    | .dec i zero pos => match c.regs i with
      | 0 => ⟨some zero, c.regs⟩
      | v+1 => ⟨some pos, put c.regs i v⟩

def after (g : Graph r n) (c : Config r n) : Nat → Config r n
  | 0 => c
  | k+1 => after g (tick g c) k

theorem tick_bound (g : Graph r n) (c : Config r n) (i : Fin r) :
    (tick g c).regs i ≤ c.regs i + 1 := by
  cases hp : c.pc with
  | none => simp [tick, hp]
  | some l =>
    cases h : g l with
    | halt => simp [tick, hp, h]
    | inc j t =>
      by_cases e : i = j <;> simp_all [tick, put]
    | dec j z p =>
      cases v : c.regs j <;> by_cases e : i = j <;> simp_all [tick, put] <;> omega

def PrefixFits (g : Graph r n) (c : Config r n) (fuel capacity : Nat) : Prop :=
  ∀ k, k ≤ fuel → ∀ i, (after g c k).regs i ≤ capacity

theorem after_bound (g : Graph r n) (c : Config r n) (k : Nat) (i : Fin r) :
    (after g c k).regs i ≤ c.regs i + k := by
  induction k generalizing c with
  | zero => simp [after]
  | succ k ih =>
    have once := tick_bound g c i
    have rest := ih (tick g c)
    simp only [after]
    omega

theorem fits_of_room (g : Graph r n) (c : Config r n) (fuel capacity : Nat)
    (room : ∀ i, c.regs i + fuel ≤ capacity) : PrefixFits g c fuel capacity := by
  intro k inside i
  have bound := after_bound g c k i
  have max := room i
  omega

abbrev Stacks (r : Nat) := Fin r → List Unit

def encodeRegs (rs : Regs r) : Stacks r := fun i => List.replicate (rs i) ()

theorem encode_put (rs : Regs r) (i : Fin r) (v : Nat) :
    encodeRegs (put rs i v) = put (encodeRegs rs) i (List.replicate v ()) := by
  funext j
  by_cases e : j = i <;> simp_all [encodeRegs, put]

@[simp] theorem decode_encode (rs : Regs r) (i : Fin r) : (encodeRegs rs i).length = rs i := by
  simp [encodeRegs]

theorem encode_injective {a b : Regs r} (eq : encodeRegs a = encodeRegs b) : a = b := by
  funext i
  simpa using congrArg (fun (s : Stacks r) => (s i).length) eq

inductive StackOp (r : Nat) where
  | push (i : Fin r)
  | pop (i : Fin r)
  | peek (slot : Nat)
  deriving Repr

/-- Each successful push consumes one cell. A full stack returns the failure
arm without changing its contents. A pop returns the positive arm only after
removing a cell. A raw top read faults on a bad slot or an empty stack. -/
def invoke (capacity : Option Nat) : StackOp r → Stacks r → Option (Bool × Stacks r)
  | .push i, s =>
    if capacity.all (fun b => decide ((s i).length < b)) then
      some (true, put s i (() :: s i))
    else some (false, s)
  | .pop i, s => match s i with
    | [] => some (false, s)
    | _ :: tail => some (true, put s i tail)
  | .peek i, s => do
    if h : i < r then
      let _ ← (s ⟨i, h⟩).head?
      return (true, s)
    else none

theorem invoke_push {bound : Option Nat} (room : bound.all (fun b => decide (rs i < b)) = true) :
    invoke bound (.push i) (encodeRegs rs) =
      some (true, encodeRegs (put rs i (rs i + 1))) := by
  simp [invoke, encode_put, room, List.replicate_succ, encodeRegs]

theorem invoke_pop_zero (h : rs i = 0) :
    invoke bound (.pop i) (encodeRegs rs) = some (false, encodeRegs rs) := by
  simp [invoke, encodeRegs, h]

theorem invoke_pop_succ (h : rs i = v+1) :
    invoke bound (.pop i) (encodeRegs rs) = some (true, encodeRegs (put rs i v)) := by
  simp [invoke, encode_put, encodeRegs, h, List.replicate_succ]

namespace Example

def addition : Graph 2 3 := fun l =>
  if l = 0 then .dec 0 2 1 else if l = 1 then .inc 1 0 else .halt

def pair (x y : Nat) : Regs 2 := fun i => if i = 0 then x else y

def start (x y : Nat) : Config 2 3 := ⟨some 0, pair x y⟩

private theorem round (x y : Nat) :
    tick addition (tick addition (start (x+1) y)) = start x (y+1) := by
  simp [tick, addition, start, pair, put]
  funext i
  by_cases h : i = 0
  · subst i; rfl
  · have e : i = 1 := by
      apply Fin.ext
      have nz : i.val ≠ 0 := fun he => h (Fin.ext he)
      have := i.isLt
      change i.val = 1
      omega
    subst i; rfl

theorem addition_result (x y : Nat) :
    after addition (start x y) (2*x + 2) = ⟨none, pair 0 (x+y)⟩ := by
  induction x generalizing y with
  | zero => simp only [Nat.zero_add]; rfl
  | succ x ih =>
    rw [show 2*(x+1)+2 = 2*x+2+1+1 by omega, after, after, round, ih]
    rw [show x+(y+1)=x+1+y by omega]

end Example

end Colang.Universality
