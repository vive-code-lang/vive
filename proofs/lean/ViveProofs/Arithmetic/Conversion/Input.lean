-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Conversion.Model
import Vive.Compiler.Correspondence.Conversion.Schema

/-!
# Supplying operands to a numerical library

Each input position is live with the declared common type, followed
by a vacant result. The corresponding argument tuple satisfies the
physical entry invariant. The lexical interpretation assigns each
operand its original bits.
-/

namespace ViveProofs.Arithmetic.Conversion

open Vive.Core Reference
open Vive.Compiler.Correspondence.Conversion
open Vive.IEEE (Precision Raw)
open FrameOccupancy.Composition (Inputs Shaped layout)

def tuple (xs : List Value) : Slots := (xs.map some ++ [none]).toArray

def words (xs : Vector UInt64 n) : Slots := tuple (xs.toList.map Value.word)

def unary (x : Value) : Slots := #[some x, none]

variable {s : Schema n}

theorem arity (spec : Interface d s) : d.args.length = n + 1 := by
  simpa using congrArg List.length spec

private theorem role {i : Nat} (spec : Interface d s) (hit : d.args[i]? = some a) :
    (i < n ∧ a.ty = s.input ∧ a.live = true) ∨ (i = n ∧ a.ty = s.output ∧ a.live = false) := by
  have count := arity spec
  have inside := (List.getElem?_eq_some_iff.mp hit).1
  have info := congrArg (fun ps : List (Ty × Bool) => ps[i]?) spec
  simp only [List.getElem?_map, hit, Option.map_some] at info
  by_cases before : i < n
  · left
    rw [List.getElem?_append_left (by simpa using before), List.getElem?_replicate, if_pos before] at info
    exact ⟨before, Prod.mk.inj (Option.some.inj info)⟩
  · have eq : i = n := by omega
    right
    simp [eq, parameter] at info
    exact ⟨eq, info⟩

private theorem tuple_slot (xs : List Value) (h : i < xs.length) : (tuple xs)[i]? = some (some xs[i]) := by
  simp [tuple, List.getElem?_append, h]

theorem supply_many {xs : List Value} (spec : Interface d s) (accept : xs.length = n)
    (numeric : s.input.isByteView = false) (stored : ∀ v ∈ xs, Shaped rs (layout rs s.input) v) :
    Inputs rs d (tuple xs) := by
  refine ⟨by simp [tuple, arity spec, accept], ?_, ?_, ?_⟩
  · intro i a hit
    rcases role spec hit with ⟨before, _, live⟩ | ⟨last, _, live⟩
    · rw [live, tuple_slot xs (by omega)]
      rfl
    · simp [tuple, live, last, ← accept]
  · intro i a hit present view
    rcases role spec hit with ⟨_, ty, _⟩ | ⟨_, _, live⟩
    · rw [ty, numeric] at view
      contradiction
    · rw [live] at present
      contradiction
  · intro i a hit present
    rcases role spec hit with ⟨before, ty, _⟩ | ⟨_, _, live⟩
    · have lt : i < xs.length := by omega
      refine ⟨xs[i], ?_, ty ▸ stored _ (List.getElem_mem ..)⟩
      rw [CallInventory.value_eq_join, tuple_slot xs lt]
      rfl
    · rw [live] at present
      contradiction

theorem supply {s : Schema} (spec : Interface d s) (numeric : s.input.isByteView = false)
    (source : Shaped rs (layout rs s.input) value) : Inputs rs d (unary value) :=
  supply_many (xs := [value]) spec rfl numeric (by simpa using source)

theorem supply_words (spec : Interface d s) (carrier : s.input = .word) (xs : Vector UInt64 n) :
    Inputs rs d (words xs) := by
  apply supply_many spec (by simp) (by rw [carrier]; rfl)
  intro v h
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
  rw [carrier]
  exact .word

theorem unary_word (w : UInt64) : inputs (unary (.word w)) 0 = w := rfl
theorem unary_float (p : Precision) (bits : Raw p) : inputs (unary (.fp p bits)) 0 = bits.toNat.toUInt64 := rfl

def rawInput (p : Precision) (i : Nat) : Vive.Compiler.Correspondence.Lexical.Term :=
  match p with
  | .binary32 => .bin .band (.input i) (.lit 0xffffffff)
  | .binary64 => .input i

theorem raw_input {env : Vive.Compiler.Correspondence.Lexical.Inputs} (p : Precision) (x : Raw p) (read : env i = x.toNat.toUInt64) :
    (rawInput p i).eval env = x.toNat.toUInt64 := by
  cases p with
  | binary64 => exact read
  | binary32 =>
    change env i &&& 0xffffffff = x.toNat.toUInt64
    rw [read]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, show (0xffffffff : UInt64).toNat = 2^32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    change x.toNat % 2^64 % 2^32 = x.toNat % 2^64
    have h : x.toNat < 2^32 := x.isLt
    omega

end ViveProofs.Arithmetic.Conversion
