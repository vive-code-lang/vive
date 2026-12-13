-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Keyed
import Vive.Core.Reference.Library.Bytes.Order.Guard.Loop

/-! A byte pattern matches if its entire range is available at the
    requested offset and the bytes at corresponding positions agree. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace ByteFields.Match
open Reference Reference.Library IndexedSort
open StructuralKeys (bit)
structure Input where
  view : ByteView
  offset : Nat
  pattern : ByteView
  length : Bytes.sized view
  position : offset < UInt64.size
  width : Bytes.sized pattern
  mem : Memory
  policy : RunPolicy
def args (r : Input) (out : Option Value) := #[Bytes.view r.view,reg r.offset,Bytes.view r.pattern,out]
def fits (r : Input) := r.offset+r.pattern.length ≤ r.view.length
def lhs (r : Input) (i : Nat) := Bytes.byte r.mem r.view (r.offset+i)
def rhs (r : Input) (i : Nat) := Bytes.byte r.mem r.pattern i
def found (r : Input) := fits r ∧ ∀ i < r.pattern.length, lhs r i = rhs r i
theorem empty (r : Input) (h : r.pattern.length=0) : found r ↔ r.offset ≤ r.view.length := by
  simp [found,fits,h]
def spec (r : Input) := Catalog.Keyed.decides r.policy r.mem (args r) (found r)

private def cut : Op := .openWindow ⟨5,0,.reg 1,.reg 4,none⟩

def code : List Instr :=
  [.jump 3, .step (.set 3 (.lit 0)) 2 2, .ret true,
   .step (.len 4 2) 4 4, .step cut 5 1, .step (.equalViews 6 5 2) 8 8,
   .step (.select .eq 3 (.reg 6) (.lit 1) (.lit 1) (.lit 0)) 7 7,
   .ret true, .step (.endLoans [5]) 6 6]

private def bank (r : Input) :=
  ((Bank.empty.set 0 (Bytes.view r.view)).set 1 (reg r.offset)).set 2 (Bytes.view r.pattern)

private def child (r : Input) :=
  {r.view with start := if r.pattern.length == 0 then r.view.start else r.view.start + r.offset,
               length := r.pattern.length}

private def pair (r : Input) : Bytes.Order.Pair := ⟨child r,r.pattern,r.mem⟩

private theorem agrees (fit : fits r) : Bytes.Order.Guard.same (pair r) ↔ found r := by
  rw [Bytes.Order.Guard.same_iff]
  by_cases zero : r.pattern.length = 0 <;>
    simp [found,fit,pair,Bytes.Order.Pair.common,Bytes.Order.Pair.a,Bytes.Order.Pair.b,child,
      lhs,rhs,Bytes.byte,zero,Nat.add_assoc]

theorem matches_ (b : Body q code 3) (r : Input) : (spec r).run p q := by
  change Produces p r.policy (Machine.frame q (args r none)) r.mem (Slices.decision (args r) r.mem (found r))
  refine Produces.start b (s := bank r) (n := 7) ?_ rfl
  refine At.jump (b.site 0) ?_
  refine At.write (b.site 3) 4 r.pattern.length.toUInt64 rfl ?_
  let s := (bank r).put 4 r.pattern.length.toUInt64
  let t := s.set 5 (Bytes.view (child r))
  have desc : readByteView (packed 7 s) 0 = .ok r.view := rfl
  have width : readArg (packed 7 s) (.reg 4) = .ok r.pattern.length.toUInt64 := rfl
  have begin_ : readWindowStart (packed 7 s) (.reg 1) r.view.length.toUInt64 r.pattern.length.toUInt64 none =
      .ok (some r.offset.toUInt64) := rfl
  have i := UInt64.toNat_ofNat_of_lt' r.position
  have n := UInt64.toNat_ofNat_of_lt' r.width
  by_cases fit : fits r
  · have pass : runOp r.policy (packed 7 s) r.mem cut = .ok ⟨true,packed 7 t,r.mem⟩ := by
      have inside : ¬ r.offset + r.pattern.length > r.view.length := Nat.not_lt.mpr fit
      simp [runOp,cut,desc,width,begin_,i,n,ByteView.window,inside,child,t,bind,Except.bind,
        pure,Except.pure,packed_set,-Array.set!_eq_setIfInBounds]
    refine At.advance (b.site 4) pass ?_
    let yes := Bytes.Order.Guard.same (pair r)
    have comparison : equalViewValues (packed 7 t) r.mem 5 2 = .ok yes :=
      Bytes.Order.Guard.result (pair r) rfl rfl
    refine At.write (b.site 5) 6 (bit yes) ?_ ?_
    · simp [runOp,comparison,bit,bind,Except.bind,pure,Except.pure,packed_set,-Array.set!_eq_setIfInBounds]
    refine At.clear (b.site 8) 5 rfl ?_
    refine At.write (b.site 6) 3 (bit yes) ?_ ?_
    · cases yes <;> rfl
    exact At.finish (b.site 7) (args r (word (bit yes))) rfl ⟨yes,rfl,rfl,rfl,agrees fit⟩
  · have miss : runOp r.policy (packed 7 s) r.mem cut = .ok ⟨false,packed 7 s,r.mem⟩ := by
      have outside : r.offset + r.pattern.length > r.view.length := Nat.lt_of_not_ge fit
      simp [runOp,cut,desc,width,begin_,i,n,ByteView.window,outside,bind,Except.bind,pure,Except.pure]
    refine At.advance (b.site 4) miss ?_
    refine At.set (b.site 1) 0 rfl ?_
    exact At.finish (b.site 2) (args r (word 0)) rfl ⟨false,rfl,rfl,rfl,by simp [found,fit]⟩
end ByteFields.Match

end ViveProofs.Libraries.Authored
