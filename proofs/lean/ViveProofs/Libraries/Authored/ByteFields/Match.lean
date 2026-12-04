-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Keyed
import Vive.Core.Reference.Library.Bytes.Model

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
def same (r : Input) (j : Nat) := ∀ i, j ≤ i → i < r.pattern.length → lhs r i = rhs r i
def found (r : Input) := fits r ∧ same r 0
theorem empty (r : Input) (h : r.pattern.length=0) : found r ↔ r.offset ≤ r.view.length := by
  simp [found,fits,same,h]
def spec (r : Input) := Catalog.Keyed.decides r.policy r.mem (args r) (found r)

def code : List Instr :=
  [.step (.len 4 0) 1 1,
   .step (.cmp .lt (.reg 4) (.reg 1)) 2 4,
   .step (.set 3 (.lit 0)) 3 3,
   .ret true,
   .step (.len 5 2) 5 5,
   .step (.len 6 0) 6 6,
   .step (.bin .sub 7 (.reg 6) (.reg 1)) 7 7,
   .step (.cmp .lt (.reg 7) (.reg 5)) 8 10,
   .step (.set 3 (.lit 0)) 9 9,
   .ret true,
   .step (.len 8 2) 11 11,
   .step (.set 10 (.lit 0)) 12 12,
   .step (.cmp .lt (.reg 10) (.reg 8)) 13 22,
   .step (.set 9 (.reg 10)) 14 14,
   .step (.bin .add 12 (.reg 1) (.reg 10)) 15 15,
   .step (.byteLoad 11 0 (.reg 12) .u8) 16 24,
   .step (.byteLoad 13 2 (.reg 10) .u8) 17 24,
   .step (.cmp .eq (.reg 11) (.reg 13)) 20 18,
   .step (.set 3 (.lit 0)) 19 19,
   .ret true,
   .step (.bin .add 10 (.reg 10) (.lit 1)) 21 21,
   .jump 12,
   .step (.set 3 (.lit 1)) 23 23,
   .ret true,.ret false]
private def bank (r : Input) (s : Bank) :=
  (((s.set 0 (Bytes.view r.view)).set 1 (reg r.offset)).set 2 (Bytes.view r.pattern)).set 3 none
private def state (r : Input) (j : Nat) (s : Bank) := ((bank r s).set 8 (reg r.pattern.length)).set 10 (reg j)
private def At_ (p : Checked) (q : CheckedProc) (r : Input) (pc : Nat) (s : Bank) (P : Prop) :=
  At p r.policy q 14 pc r.mem s (Slices.decision (args r) r.mem P)
variable {r : Input}
private theorem end_ (site : q.code[pc]? = some (.step (.set 3 (.lit (bit b))) next next))
    (success : q.code[next]? = some (.ret true)) (claim : b=true ↔ P) (s : Bank) :
    At_ p q r pc (bank r s) P := by
  refine At.write site 3 (bit b) rfl ?_
  exact At.finish success (args r (word (bit b))) rfl ⟨b,rfl,rfl,rfl,claim⟩
private theorem more (eq : (lhs r j).toUInt64 = (rhs r j).toUInt64) : same r j = same r (j+1) := by
  have one : lhs r j = rhs r j := by simpa using congrArg UInt64.toUInt8 eq
  apply propext
  constructor
  · exact fun h i hi => h i (by omega)
  · intro h i lo hi
    by_cases e : i=j
    · subst i; exact one
    exact h i (by omega) hi
private theorem fetch (site : q.code[pc]? = some (.step (.byteLoad dst src t .u8) yes no))
    (length : Bytes.sized v) (pos : j < v.length)
    (desc : readByteView (packed n s) src=.ok v) (offset : readArg (packed n s) t=.ok j.toUInt64)
    (next : At p pol q n yes m (s.put dst (Bytes.byte m v j).toUInt64) P) : At p pol q n pc m s P := by
  refine At.write site dst _ ?_ next
  rw [Bytes.load length pos desc offset,IndexedSort.Keys.packed_set]
private theorem scan (b : Body q code 10) (fit : fits r) (j : Nat) (ok : j≤r.pattern.length) (s : Bank) :
    At_ p q r 12 (state r j s) (same r j) := by
  refine At.lt (b.site 12) (Nat.lt_of_le_of_lt ok r.width) r.width rfl rfl ?_ ?_
  · intro curr
    refine At.write (b.site 13) 9 j.toUInt64 rfl ?_
    refine At.compute (b.site 14) 12 (UInt64.ofNat_add r.offset j).symm rfl ?_
    have inside : r.offset+j < r.view.length := by unfold fits at fit; omega
    refine fetch (b.site 15) r.length inside rfl rfl ?_
    refine fetch (b.site 16) r.width curr rfl rfl ?_
    refine StructuralKeys.Owner.cmp (b.site 17) (lhs r j).toUInt64 (rhs r j).toUInt64 rfl ?_ ?_
    · intro eq
      refine At.compute (b.site 20) 10 (UInt64.ofNat_add j 1).symm rfl ?_
      refine At.jump (b.site 21) ?_
      rw [more eq]
      exact At.rebase (scan b fit (j+1) curr) rfl
    · intro diff
      have no : ¬same r j := fun h => diff (congrArg UInt8.toUInt64 (h j (Nat.le_refl _) curr))
      exact At.rebase (end_ (r:=r) (b:=false) (P:=same r j) (b.site 18) (b.site 19) (by simp [no])) rfl
  · intro last
    have yes : same r j := by intro _ _ _; omega
    exact At.rebase (end_ (r:=r) (b:=true) (P:=same r j) (b.site 22) (b.site 23) (by simp [yes])) rfl
termination_by r.pattern.length-j

theorem matches_ (b : Body q code 10) (r : Input) : (spec r).run p q := by
  change Produces p r.policy (Machine.frame q (args r none)) r.mem (Slices.decision (args r) r.mem (found r))
  refine Produces.start b (s:=bank r Bank.empty) (n:=14) ?_ rfl
  refine At.write (b.site 0) 4 r.view.length.toUInt64 rfl ?_
  refine At.lt (b.site 1) r.length r.position rfl rfl ?_ ?_
  · intro over
    have no : ¬found r := fun h => by have le:=h.1; unfold fits at le; omega
    exact At.rebase (end_ (r:=r) (b:=false) (P:=found r) (b.site 2) (b.site 3) (by simp [no])) rfl
  intro rest
  refine At.write (b.site 4) 5 r.pattern.length.toUInt64 rfl ?_
  refine At.write (b.site 5) 6 r.view.length.toUInt64 rfl ?_
  refine At.compute (b.site 6) 7 (UInt64.ofNat_sub (Nat.le_of_not_gt rest)).symm rfl ?_
  have room := Nat.lt_of_le_of_lt (Nat.sub_le r.view.length r.offset) r.length
  refine At.lt (b.site 7) room r.width rfl rfl ?_ ?_
  · intro over
    have no : ¬found r := fun h => by have le:=h.1; unfold fits at le; omega
    exact At.rebase (end_ (r:=r) (b:=false) (P:=found r) (b.site 8) (b.site 9) (by simp [no])) rfl
  intro ok
  have fit : fits r := by unfold fits; omega
  refine At.write (b.site 10) 8 r.pattern.length.toUInt64 rfl ?_
  refine At.write (b.site 11) 10 0 rfl ?_
  simp only [found,fit,true_and]
  exact At.rebase (scan b fit 0 (Nat.zero_le _)) rfl
end ByteFields.Match

end ViveProofs.Libraries.Authored
