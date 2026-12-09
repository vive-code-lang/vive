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
  if zero && p.start != .carry then byte x else byte (p.update.eval z x)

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

private theorem follows (j : Nat) :
    orderedLow .u8 p.update read (if i = 0 then p.start.seed (read 0) z else z) (j+1) =
      history p read i z (j+1) := by
  induction j with
  | zero =>
    by_cases cursor : i = 0
    · by_cases reset : p.start = .carry
      · simp [cursor,reset,history,update,Start.seed,orderedLow]
        exact trim_left h z _
      · simpa [cursor,reset,history,update] using first h read z reset
    · simp [cursor,history,update,orderedLow]
      exact trim_left h z _
  | succ j ih =>
    rw [history,orderedLow,ih]
    simp [update]; rfl

theorem result (j : Nat) (fit : j < 16) :
    p.lanes read i z j = history p read i z (j+1) := by
  obtain ⟨c,good,op,pad,wrap⟩ := matches_ h
  have arg : (fun k => if p.negate then -read k else read k) = encode p.update read :=
    funext (fun k => wrap (read k))
  have v := lane h.2.2.1 pad op read (.inl h.1) good
      (if i = 0 then p.start.seed (read 0) z else z) ⟨j,h.2.1 ▸ fit⟩
  rw [Plan.lanes,arg,v]
  simp only [h.1]
  exact follows h read i z j

end ViveProofs.Renderer.Views.Prefix
