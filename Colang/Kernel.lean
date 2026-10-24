import Colang.Memory

namespace Colang.Kernel

open Colang.Memory

/-- Each iteration writes one word of its destination. Reads can name the old word
    there or the corresponding word of a read-only input. All arithmetic wraps. -/
inductive Lane (reads scalars : Nat) where
  | old
  | input (id : Fin reads)
  | arg (id : Fin scalars)
  | add (a b : Lane reads scalars)
  | mul (a b : Lane reads scalars)

def Lane.eval (old : UInt32) (input : Fin r → UInt32) (arg : Fin s → UInt32) :
    Lane r s → UInt32
  | .old => old
  | .input i => input i
  | .arg i => arg i
  | .add a b => a.eval old input arg + b.eval old input arg
  | .mul a b => a.eval old input arg * b.eval old input arg

/-- Erased loop-body IR. Loads address pointer arguments by number, with the
    destination at zero. Arity and access capabilities are absent. -/
inductive Word where
  | load (ptr : Nat)
  | arg (slot : Nat)
  | add (a b : Word)
  | mul (a b : Word)

def Lane.lower : Lane r s → Word
  | .old => .load 0
  | .input i => .load (i.val + 1)
  | .arg i => .arg i.val
  | .add a b => .add a.lower b.lower
  | .mul a b => .mul a.lower b.lower

abbrev Heap := Address → UInt32

/-- ABI argument file. The lowering theorem only inspects declared slots. -/
structure Frame where
  ptr : Nat → Span
  arg : Nat → UInt32

/-- Relative span lengths and aliasing establish snapshot semantics for a
    destructive loop. Read-only inputs may overlap each other. -/
def Callable (reads : Nat) (f : Frame) : Prop :=
  ∀ i : Fin reads, (f.ptr 0).len ≤ (f.ptr (i.val + 1)).len ∧
    (f.ptr 0).disjoint (f.ptr (i.val + 1))

instance (r : Nat) (f : Frame) : Decidable (Callable r f) := by
  unfold Callable
  infer_instance

/-- Check a signature against the live allocation layout. The surrounding
    ownership judgment supplies the write and read grants for the call. -/
structure CheckedCall (r : Nat) (f : Frame) (sizes : Layout) : Prop where
  callable : Callable r f
  dstFits : (f.ptr 0).fits sizes
  inputFits : ∀ i : Fin r, (f.ptr (i.val + 1)).fits sizes

instance : Decidable (CheckedCall r f sizes) :=
  decidable_of_iff (Callable r f ∧ (f.ptr 0).fits sizes ∧
    ∀ i : Fin r, (f.ptr (i.val + 1)).fits sizes)
    ⟨fun ⟨hc, hd, hi⟩ => ⟨hc, hd, hi⟩, fun h => ⟨h.callable, h.dstFits, h.inputFits⟩⟩

def checkCall (r : Nat) (f : Frame) (sizes : Layout) : Bool := decide (CheckedCall r f sizes)

theorem checkCall_iff : checkCall r f sizes = true ↔ CheckedCall r f sizes := decide_eq_true_iff

/-- The source describes each result as a function of the input snapshot. -/
def result (e : Lane r s) (f : Frame) (initial : Heap) (i : Nat) : UInt32 :=
  e.eval (initial ((f.ptr 0).addr i))
    (fun b => initial ((f.ptr (b.val + 1)).addr i)) (fun a => f.arg a.val)

def Word.eval (f : Frame) (h : Heap) (i : Nat) : Word → UInt32
  | .load slot => h ((f.ptr slot).addr i)
  | .arg slot => f.arg slot
  | .add a b => a.eval f h i + b.eval f h i
  | .mul a b => a.eval f h i * b.eval f h i

def Word.loads : Word → List Nat
  | .load slot => [slot]
  | .arg _ => []
  | .add a b | .mul a b => a.loads ++ b.loads

private theorem lower_slots (e : Lane r s) {slot : Nat} (hs : slot ∈ e.lower.loads) :
    slot = 0 ∨ ∃ i : Fin r, slot = i.val + 1 := by
  induction e with
  | old => exact .inl (by simpa [Lane.lower, Word.loads] using hs)
  | input i => exact .inr ⟨i, by simpa [Lane.lower, Word.loads] using hs⟩
  | arg => simp [Lane.lower, Word.loads] at hs
  | add a b ha hb | mul a b ha hb =>
    rcases List.mem_append.mp hs with h | h
    · exact ha h
    · exact hb h

/-- Any actual erased load addresses a live cell in the raw bounds-checking
    machine, for every accepted call and every iteration. -/
theorem load_noFault (e : Lane r s) (ok : CheckedCall r f sizes) {k slot : Nat}
    (hk : k < (f.ptr 0).len) (hs : slot ∈ e.lower.loads) (mem : Store) :
    ∃ next word, step? sizes mem ⟨(f.ptr slot).addr k, .load⟩ = some (next, word) := by
  obtain ⟨fits, bound⟩ : (f.ptr slot).fits sizes ∧ k < (f.ptr slot).len := by
    rcases lower_slots e hs with rfl | ⟨i, rfl⟩
    · exact ⟨ok.dstFits, hk⟩
    · exact ⟨ok.inputFits i, Nat.lt_of_lt_of_le hk (ok.callable i).1⟩
  exact access_noFault mem (l := ⟨f.ptr slot, .read⟩) (op := ⟨k, .load⟩) fits
    ⟨bound, Or.inr rfl⟩

theorem store_noFault (ok : CheckedCall r f sizes) {k : Nat}
    (hk : k < (f.ptr 0).len) (v : UInt32) (mem : Store) :
    ∃ next word, step? sizes mem ⟨(f.ptr 0).addr k, .store v.toNat⟩ = some (next, word) :=
  access_noFault mem (l := ⟨f.ptr 0, .write⟩) (op := ⟨k, .store v.toNat⟩) ok.dstFits
    ⟨hk, Or.inl rfl⟩

private theorem eval_lower (e : Lane r s) (f : Frame) (h : Heap) (i : Nat) :
    e.lower.eval f h i = result e f h i := by
  induction e <;> simp_all [Lane.lower, Word.eval, result, Lane.eval]

/-- Target machine after k sequential destructive stores, reading the current heap. -/
def run (code : Word) (f : Frame) (initial : Heap) : Nat → Heap
  | 0 => initial
  | k + 1 => fun addr =>
    let h := run code f initial k
    if addr = (f.ptr 0).addr k then code.eval f h k else h addr

/-- The erased machine only touches the destination prefix. -/
theorem run_frame (code : Word) (f : Frame) (h : Heap) (k : Nat) (a : Address)
    (outside : ∀ j < k, a ≠ (f.ptr 0).addr j) : run code f h k a = h a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [run, if_neg (outside k (Nat.lt_succ_self k))]
    exact ih fun j hj => outside j (Nat.lt_succ_of_lt hj)

private theorem offset_ne (v : Span) {i j : Nat} (hne : i ≠ j) :
    v.addr i ≠ v.addr j := by
  intro h
  have hi := congrArg Prod.snd h
  simp only [Span.addr] at hi
  omega

/-- A machine-level access made while computing one iteration. -/
inductive Access (code : Word) (f : Frame) (i : Nat) : Event → Prop where
  | load (slot : Nat) (used : slot ∈ code.loads) :
    Access code f i ⟨(f.ptr slot).addr i, .load⟩
  | store (value : UInt32) :
    Access code f i ⟨(f.ptr 0).addr i, .store value.toNat⟩

private theorem store_apart_from_load (e : Lane r s) (call : Callable r f)
    {i j slot : Nat} (hi : i < (f.ptr 0).len) (hj : j < (f.ptr 0).len)
    (hne : i ≠ j) (used : slot ∈ e.lower.loads) : (f.ptr 0).addr i ≠ (f.ptr slot).addr j := by
  rcases lower_slots e used with rfl | ⟨input, rfl⟩
  · exact offset_ne _ hne
  · exact Span.disjoint_addr_ne (call input).2 hi (Nat.lt_of_lt_of_le hj (call input).1)

/-- Independent iterations cannot race, even when their individual memory
    operations interleave. Nothing requires treating an iteration as atomic. -/
theorem iterations_noRace (e : Lane r s) (call : Callable r f)
    {i j : Nat} (hi : i < (f.ptr 0).len) (hj : j < (f.ptr 0).len) (hne : i ≠ j)
    (x : Access e.lower f i a) (y : Access e.lower f j b) : ¬ a.races b := by
  intro ⟨alias, writes⟩
  cases x with
  | load slot used =>
    cases y with
    | load => simp [Action.mode] at writes
    | store => exact store_apart_from_load e call hj hi hne.symm used alias.symm
  | store =>
    cases y with
    | load slot used => exact store_apart_from_load e call hi hj hne used alias
    | store => exact offset_ne _ hne alias

private theorem next_value (body : Lane r s) (f : Frame) (h : Heap)
    (call : Callable r f) {k : Nat} (hk : k < (f.ptr 0).len) :
    body.lower.eval f (run body.lower f h k) k = result body f h k := by
  rw [eval_lower]
  unfold result
  congr 1
  · exact run_frame _ _ _ _ _ fun j hj => offset_ne _ (by omega)
  · funext b
    apply run_frame
    intro j hj heq
    exact Span.disjoint_addr_ne (call b).2 (by omega : j < (f.ptr 0).len)
      (Nat.lt_of_lt_of_le hk (call b).1) heq.symm

/-- For every accepted call, executing the erased, in-place loop returns exactly
    the value specified from the original snapshot at each written address. -/
theorem run_refines (body : Lane r s) (f : Frame) (h : Heap) (call : Callable r f)
    {k : Nat} (hk : k ≤ (f.ptr 0).len) {i : Nat} (hi : i < k) :
    run body.lower f h k ((f.ptr 0).addr i) = result body f h i := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : i = k
    · subst i
      simp only [run, if_pos rfl]
      exact next_value body f h call (by omega)
    · simp only [run, if_neg (offset_ne (f.ptr 0) he)]
      exact ih (by omega) (by omega)

private def Word.toC : Word → String
  | .load slot => s!"v{slot}[i]"
  | .arg slot => s!"a{slot}"
  | .add a b => "(" ++ a.toC ++ " + " ++ b.toC ++ ")"
  | .mul a b => "(" ++ a.toC ++ " * " ++ b.toC ++ ")"

/-- C11 rendering for the target measured in bench/. On this ABI uint32_t is
    unsigned int. Genuine live initialized uint32_t arrays, pointer provenance,
    aligned native bounds, and the caller's read/write grants are FFI premises.
    The Lean refinement above covers the loop IR, not the C toolchain. -/
def emit (name : String) (body : Lane r s) : String :=
  let inputs := (List.range r).map fun i => s!"const uint32_t *restrict v{i + 1}"
  let args := (List.range s).map fun i => s!"uint32_t a{i}"
  let params := ["uint32_t *restrict v0"] ++ inputs ++ ["size_t n"] ++ args
  "void " ++ name ++ "(" ++ String.intercalate ", " params ++ ") {\n" ++
  "  for (size_t i = 0; i < n; ++i) v0[i] = " ++ body.lower.toC ++ ";\n}\n"

def affine : Lane 0 2 := .add (.mul .old (.arg 0)) (.arg 1)
def axpy : Lane 1 1 := .add .old (.mul (.arg 0) (.input 0))

private def pair (dst src : Span) : Frame :=
  ⟨fun i => if i = 0 then dst else src, fun _ => 0⟩

-- Disjoint pieces of one live allocation are accepted, an overlapping input,
-- undersized input, and a missing destination allocation are rejected.
example : checkCall 1 (pair ⟨0, 0, 4⟩ ⟨0, 4, 4⟩) #[8] = true := by decide
example : checkCall 1 (pair ⟨0, 0, 4⟩ ⟨0, 3, 4⟩) #[8] = false := by decide
example : checkCall 1 (pair ⟨0, 0, 4⟩ ⟨0, 4, 3⟩) #[8] = false := by decide
example : checkCall 0 (pair ⟨999, 0, 1⟩ ⟨0, 0, 0⟩) #[] = false := by decide

/-- Shifting a two-word copy forward one cell overwrites its next input.
    Removing the alias premise makes sequential lowering observably wrong. -/
example :
    let f := pair ⟨0, 1, 2⟩ ⟨0, 0, 2⟩
    let initial : Heap := fun addr => addr.2.toUInt32
    let copy : Lane 1 0 := .input 0
    (run copy.lower f initial 2 (0, 2), result copy f initial 1) = (0, 1) := by decide

def translationUnit : String :=
  "#include <stddef.h>\n#include <stdint.h>\n\n" ++
  emit "colang_affine" affine ++ "\n" ++ emit "colang_axpy" axpy

end Colang.Kernel
