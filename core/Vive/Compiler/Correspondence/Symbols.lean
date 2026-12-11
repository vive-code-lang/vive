-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Expression.Actions
import Vive.Compiler.Correspondence.Run

/-! Source inputs and earlier expression results are numbered in evaluation
order. Tracking their positions avoids expanding shared subexpressions. -/
namespace Vive.Compiler.Correspondence
open Core Reference

abbrev Shape := Array Symbol
abbrev Env := Array Slots

def Symbol.get (env : Env) : Symbol → Option (Option Value)
  | .vacant => some none
  | .word w => some (.some (.word w))
  | .value i j => env[i]?.map fun row => row[j]!

def Shape.read (shape : Shape) : Arg → Symbol
  | .lit w => .word w
  | .reg i => shape[i]!

/-- A recorded slot's producer already ran. Pushing later results cannot
    change its interpretation. -/
structure Models (env : Env) (shape : Shape) (slots : Slots) : Prop where
  size : shape.size = slots.size
  get : ∀ (i : Nat), Symbol.get env shape[i]! = some slots[i]!

theorem Models.push (h : Models env shape slots) (row : Slots) :
    Models (env.push row) shape slots := by
  refine ⟨h.size, fun i => ?_⟩
  have prior := h.get i
  cases t : shape[i]! with
  | vacant | word => simpa [t,Symbol.get] using prior
  | value n j =>
    simp only [t,Symbol.get] at prior ⊢
    have inside : n < env.size := by
      simp at prior
      obtain ⟨_,found,_⟩ := prior
      exact (Array.getElem?_eq_some_iff.mp found).1
    simpa [Array.getElem?_push_lt inside,getElem?_pos env n inside] using prior

theorem Models.put (h : Models env shape slots) (produced : Symbol.get env sym = some v) :
    Models env (shape.set! k sym) (slots.set! k v) := by
  refine ⟨by simpa using h.size, fun i => ?_⟩
  by_cases same : k = i
  · subst k
    by_cases inside : i < slots.size
    · have fits : i < shape.size := by rwa [h.size]
      simpa [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,inside,fits,Array.set!_eq_setIfInBounds] using produced
    · have past : ¬ i < shape.size := by rwa [h.size]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,inside,past,Array.set!_eq_setIfInBounds]
      rfl
  · simpa [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.set!_eq_setIfInBounds,same] using h.get i

theorem Models.live (h : Models env shape slots) (held : liveAt slots i = .ok v) :
    Symbol.get env shape[i]! = some (some v) := by
  unfold liveAt at held
  cases found : slots[i]? <;> simp [found,throw] at held
  rename_i entry
  cases entry <;> simp at held
  rw [h.get]
  simpa [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,found] using held

theorem Models.word (h : Models env shape slots) (read : readArg slots arg = .ok w) :
    Symbol.get env (shape.read arg) = some (some (.word w)) := by
  cases arg with
  | lit _ => cases read; rfl
  | reg i =>
    obtain ⟨v,held,written⟩ := Result.bind_ok read
    cases v <;> simp [throw,pure,Except.pure] at written
    subst w
    exact h.live held

theorem Models.view (h : Models env shape slots) (read : readByteView slots i = .ok v) :
    Symbol.get env shape[i]! = some (some (.byteView v)) := by
  obtain ⟨w,held,written⟩ := Result.bind_ok read
  cases w <;> simp [throw,pure,Except.pure] at written
  subst v
  exact h.live held

theorem Models.gather (h : Models env shape slots) (args : List Nat) :
    ((args.map fun i => shape[i]!).map fun s => (s.get env).join).toArray =
      (args.map fun i => slots[i]!).toArray := by
  simp [List.map_map,Function.comp_def,h.get]

def Shape.restore (shape : Shape) (args : List Nat) (event : Nat) : Shape :=
  args.zipIdx.foldl (fun xs (i,j) => xs.set! i (.value event j))
    (args.foldl (fun xs i => xs.set! i .vacant) shape)

theorem Models.restore (h : Models env shape slots) (args : List Nat) (row : Slots) :
    Models (env.push row) (shape.restore args env.size) (restoreArgs (moveArgs slots args) args row) := by
  have moved (ks : List Nat) : ∀ {a b}, Models env a b →
      Models env (ks.foldl (fun xs i => xs.set! i .vacant) a) (moveArgs b ks) := by
    induction ks with
    | nil => exact fun h => h
    | cons k ks ih => exact fun h => ih (h.put (k := k) (sym := .vacant) rfl)
  have restored (ps : List (Nat × Nat)) : ∀ {a b}, Models (env.push row) a b →
      Models (env.push row) (ps.foldl (fun xs (i,j) => xs.set! i (.value env.size j)) a)
        (ps.foldl (fun xs (i,j) => xs.set! i row[j]!) b) := by
    induction ps with
    | nil => exact fun h => h
    | cons pair ps ih =>
      obtain ⟨i,j⟩ := pair
      exact fun h => ih (h.put (k := i) (sym := .value env.size j) (by simp [Symbol.get]))
  exact restored _ ((moved _ h).push row)

/-- Initially each slot is the value at its own position in the first row. -/
def Shape.inputs (size : Nat) : Shape :=
  Array.ofFn fun i : Fin size => .value 0 i

theorem Models.identity (s : Slots) : Models #[s] (Shape.inputs s.size) s := by
  refine ⟨by simp [Shape.inputs],fun i => ?_⟩
  by_cases h : i < s.size
  · simp [Shape.inputs,Symbol.get,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,h]
  · have absent : s[i]? = none := Array.getElem?_eq_none (Nat.le_of_not_gt h)
    simp [Shape.inputs,Array.getElem?_ofFn,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,h,absent]
    rfl

/-- Live inputs precede a fresh result and vacant temporaries. -/
def Shape.initial (inputs locals : Nat) : Shape :=
  Shape.inputs inputs ++ Array.replicate (locals + 1) .vacant

theorem Models.entry (vacant : VacantLocals proc locals)
    (count : args.size = inputs+1) (fresh : args[inputs]? = some none) :
    Models #[args] (Shape.initial inputs locals) (entrySlots proc args) := by
  rw [entry_vacant_locals vacant]
  refine ⟨by simp [Shape.initial,Shape.inputs,count]; omega, fun i => ?_⟩
  simp only [Shape.initial,Shape.inputs,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
  by_cases arg : i < inputs
  · rw [Array.getElem?_append_left (by simp [arg]),Array.getElem?_append_left (by omega)]
    simp [arg,Symbol.get,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
  · rw [Array.getElem?_append_right (by simp; omega)]
    by_cases first : i = inputs
    · subst i
      rw [Array.getElem?_append_left (by omega)]
      simp [fresh,Symbol.get]
    · rw [Array.getElem?_append_right (by omega)]
      by_cases inside : i - args.size < locals
      · have ok : i - inputs < locals + 1 := by omega
        simp [inside,ok,Symbol.get]
      · have no : ¬i - inputs < locals+1 := by omega
        simp [inside,no,Array.getElem?_replicate]
        rfl

end Vive.Compiler.Correspondence
