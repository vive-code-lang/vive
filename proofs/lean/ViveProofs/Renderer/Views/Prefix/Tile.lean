-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Prefix.Tile
import ViveProofs.Renderer.Views.Prefix.Network

/-! The first lane uses the incoming state at every nonzero
    cursor. A zero-cursor initializer selects the cell itself. -/
namespace ViveProofs.Renderer.Views.Prefix
open Vive Core.IR Core.Loops.Lanes
open Core.Loops.Lanes.Prefix.Narrow
open C.Views.Prefix

abbrev byte (x : UInt64) := x &&& 255

def update (p : Plan) (zero : Bool) (z x : UInt64) :=
  if zero && p.start != .carry then byte x else byte (p.eval z x)

def history (p : Plan) (read : Nat → UInt64) (i z : UInt64) : Nat → UInt64
  | 0 => z
  | j+1 => update p (i == 0 && j == 0) (history p read i z j) (read j)

variable {p : Plan} (h : p.valid) (read : Nat → UInt64) (i z : UInt64)
include h

private theorem matches_ :
    ∃ c, Combine.forScan? p.update = some c ∧ p.vector.op.eval = c.eval ∧ p.vector.pad = c.identity ∧
      (∀ x, (if p.negate then -x else x) = encode p.update (fun _ => x) 0) := by
  have m := h.2.2.2
  unfold Plan.mode at m
  unfold Plan.update
  split at m
  · obtain ⟨⟨op,pad⟩,_⟩ := (by simpa using m : (p.vector.op = .add ∧ p.vector.pad = 0) ∧ _)
    simp_all [Combine.forScan?,Combine.ofBin?,Combine.identity,encode]; rfl
  · cases op : p.vector.op <;> simp_all [Combine.forScan?,Combine.ofBin?,Combine.identity,encode] <;> rfl

private theorem first (start : p.start ≠ .carry) :
    orderedLow .u8 p.update read (p.start.seed (read 0) z) 1 = byte (read 0) := by
  obtain ⟨co,good,_⟩ := matches_ h
  have base := firstCell .u8 (.inl rfl) p.update good read
  have mode := h.2.2.2
  unfold Plan.mode at mode
  cases neg : p.negate <;> cases op : p.vector.op <;>
    simp [neg,op,start] at mode <;> simpa [neg,op,Plan.update,Start.seed,mode.2] using base

private theorem trim_left (a b) :
    byte (p.update.eval (byte a) b) = byte (p.update.eval a b) := by
  have mode := h.2.2.2
  have valid : (p.update matches .add | .sub | .mul | .band | .bor | .xor) := by
    unfold Plan.mode at mode
    cases neg : p.negate <;> cases op : p.vector.op <;> simp_all [Plan.update]
  have low (u v) : byte (p.update.eval (byte u) (byte v)) = byte (p.update.eval u v) :=
    lowOp .u8 (.inl rfl) p.update valid u v
  have again : byte (byte a) = byte a := by simp [byte,UInt64.and_assoc]
  rw [←low (byte a) b,again,low]

private theorem follows (plain : p.relation = none) (j : Nat) :
    orderedLow .u8 p.update read (if i = 0 then p.start.seed (read 0) z else z) (j+1) =
      history p read i z (j+1) := by
  induction j with
  | zero =>
    by_cases cursor : i = 0
    · by_cases reset : p.start = .carry
      · simp [cursor,reset,history,update,Plan.eval,plain,Start.seed,orderedLow]
        exact trim_left h z _
      · simpa [cursor,reset,history,update] using first h read z reset
    · simp [cursor,history,update,Plan.eval,plain,orderedLow]
      exact trim_left h z _
  | succ j ih =>
    rw [history,orderedLow,ih]
    simp [update,Plan.eval,plain]; rfl

private theorem arithmetic (plain : p.relation = none) (j : Nat) (fit : j < 16) :
    p.lanes read i z j = history p read i z (j+1) := by
  obtain ⟨c,good,op,pad,wrap⟩ := matches_ h
  have arg : (fun k => if p.negate then -read k else read k) = encode p.update read :=
    funext (fun k => wrap (read k))
  have v := lane h.2.2.1 pad op read (.inl h.1) good
      (if i = 0 then p.start.seed (read 0) z else z) ⟨j,h.2.1 ▸ fit⟩
  simp only [Plan.lanes,plain,arg,v]
  simp only [h.1]
  exact follows h read i z plain j

open Core.Loops.Lanes.Prefix

omit h in
theorem bit (c : Relation) (x y : UInt64) : Predicate.Bit (c.eval x y) := by
  unfold Relation.eval Relation.yes Relation.no
  split <;> split <;> simp [Predicate.Bit]

omit h in
private theorem keepBit (c : Relation) (x y : UInt64) : byte (c.eval x y) = c.eval x y := by
  rcases bit c x y with b|b <;> rw [b] <;> decide

omit h in
private theorem compared (rel : p.relation = some c) (n : Nat) :
    Predicate.ordered? (p.first read i) (fun j x => some (c.eval x (read j))) z n =
      some (history p read i z n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Predicate.ordered?,history,ih]
    by_cases start : i = 0 ∧ p.start ≠ .carry
    · by_cases first : n = 0 <;> simp [Plan.first,update,Plan.eval,rel,keepBit,start.1,start.2,first] <;> rfl
    · have no : ¬ ((i = 0 ∧ n = 0) ∧ p.start ≠ .carry) := fun h => start ⟨h.1.1,h.2⟩
      simp [Plan.first,update,Plan.eval,rel,keepBit,start,no]

omit h in
private theorem input (c : Relation) (first : Option UInt64) (j : Nat) :
    Predicate.input? .u8 first (fun k x => some (c.eval x (read k))) j =
      some (c.input read first j) := by
  cases first <;> cases j <;> first | rfl | (rename_i j; cases j <;> rfl)

theorem result (allow : p.eligible i z) (j : Nat) (fit : j < 16) :
    p.lanes read i z j = history p read i z (j+1) := by
  cases rel : p.relation with
  | none => exact arithmetic h read i z rel j fit
  | some c =>
    have entry : (p.first read i).isSome ∨ Predicate.Bit z := by
      obtain no | reset | small := allow
      · simp [rel] at no
      · exact .inl (by simp [Plan.first,reset])
      · exact .inr (Predicate.bit_of_bound (UInt64.le_iff_toNat_le.mp small))
    have live : j < p.vector.width := h.2.1 ▸ fit
    have yes := Predicate.prefixResult .u8 (p.first read i) (fun k x => some (c.eval x (read k))) z entry
      (fun k _ x _ y e => Option.some.inj e ▸ bit c x (read k))
      (c.input read (p.first read i)) (fun k _ => input read c _ k) live (h.2.2.1.1 ▸ live)
    simp only [Plan.lanes,rel]
    rw [spin h.2.2.1 _ _ _ (Nat.le_refl _) ⟨j,live⟩]
    exact Option.some.inj (yes.1.symm.trans (compared read i z rel (j+1)))

omit h in
theorem continues : p.eligible (i+16) (history p read i z 16) := by
  cases rel : p.relation with
  | none => exact .inl rel
  | some c =>
    apply Or.inr; apply Or.inr
    rw [history]
    simp only [update,Plan.eval,rel,keepBit]
    rcases bit c (history p read i z 15) (read 15) with b|b <;> simp [b]

end ViveProofs.Renderer.Views.Prefix
