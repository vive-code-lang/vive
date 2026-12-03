-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.MaskedRotate
import Vive.Core.Optimize.MaskedRotateProof

/-! Instruction sites and register relationships selected by the
    masked rotation optimization. -/
namespace ViveProofs.Renderer.Rotation
open Vive.Core
open MaskedRotate (Run)

def shift (left : Bool) : Bin := if left then .shl else .shr
def size (w : WordWidth) := UInt64.ofNat w.bits
def mask (w : WordWidth) := UInt64.ofNat (2^w.bits-1)

def site (q : CheckedProc) (at_ : Nat) (op : Bin) (dst : Nat) (x y : Arg) (next : Nat) :=
  ∃ no, q.code[at_]? = some (.step (.bin op dst x y) next no)

def either (x y a b : Arg) := (x = a ∧ y = b) ∨ (x = b ∧ y = a)

def commutative (q : CheckedProc) (at_ : Nat) (op : Bin) (dst : Nat) (x y : Arg) (next : Nat) :=
  ∃ a b, either a b x y ∧ site q at_ op dst a b next

structure Shape (q : CheckedProc) (f : Bin) (first : Nat) (x n : Arg)
    (run : Run) (sub next join last : Nat) : Prop where
  direction : f = shift run.leftFirst
  small : run.width ≠ .u64
  count : n ≠ .reg first
  input : x ≠ .reg first
  again : x ≠ .reg run.complement
  distinct : first ≠ run.complement
  disjoint : run.second ≠ first
  complement : site q sub .sub run.complement (.lit (size run.width)) n next
  opposite : site q next (shift !run.leftFirst) run.second x (.reg run.complement) join
  merge : commutative q join .bor run.merged (.reg first) (.reg run.second) last
  masked : commutative q last .band run.result (.reg run.merged) (.lit (mask run.width)) run.finish

private theorem allowed {next_ : Option α} (h : (do guard (b : Bool); next_) = some v) :
    b = true ∧ next_ = some v := by cases b <;> first | contradiction | exact ⟨rfl,h⟩

private theorem starts {f : Bin} {k : Bool → Option α}
    (h : (match f with | .shl => some true >>= k | .shr => some false >>= k | _ => none >>= k) = some v) :
    ∃ d, f = shift d ∧ k d = some v := by
  cases f <;> try contradiction
  · exact ⟨true,rfl,h⟩
  · exact ⟨false,rfl,h⟩

private theorem widths {n : UInt64} {k : WordWidth → Option α}
    (h : (match n.toNat with
      | 8 => some IR.WordWidth.u8 >>= k | 16 => some IR.WordWidth.u16 >>= k
      | 32 => some IR.WordWidth.u32 >>= k | _ => none >>= k) = some v) :
    ∃ w, n = size w ∧ w ≠ .u64 ∧ k w = some v := by
  split at h <;> try contradiction
  · exact ⟨.u8,UInt64.toNat_inj.mp (by assumption),by decide,h⟩
  · exact ⟨.u16,UInt64.toNat_inj.mp (by assumption),by decide,h⟩
  · exact ⟨.u32,UInt64.toNat_inj.mp (by assumption),by decide,h⟩

theorem selected (h0 : MaskedRotate.afterShift? q f first x n sub = some run) :
    ∃ next join last, Shape q f first x n run sub next join last := by
  unfold MaskedRotate.afterShift? at h0
  obtain ⟨d,initial,h1⟩ := starts h0
  obtain ⟨_,step1,h2⟩ := Option.bind_eq_some.mp h1
  split at h2 <;> try contradiction
  rename_i c k n_ next fail_
  obtain ⟨w,rfl,small,h3⟩ := widths h2
  obtain ⟨valid,h4⟩ := allowed h3
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at valid
  obtain ⟨⟨⟨⟨eq,count⟩,input⟩,again⟩,distinct⟩ := valid
  subst n_
  obtain ⟨_,step2,h5⟩ := Option.bind_eq_some.mp h4
  split at h5 <;> try contradiction
  rename_i op j raw amt join ignored_
  obtain ⟨rev,h6⟩ := allowed h5
  have direction : op = shift !d := by cases op <;> cases d <;> first | contradiction | rfl
  obtain ⟨inputs,h7⟩ := allowed h6
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at inputs
  obtain ⟨⟨raw_,shift_⟩,disjoint⟩ := inputs
  subst raw
  subst amt
  obtain ⟨_,step3,h8⟩ := Option.bind_eq_some.mp h7
  split at h8 <;> try contradiction
  rename_i i l r last err_
  obtain ⟨match_,h9⟩ := allowed h8
  obtain ⟨_,step4,h10⟩ := Option.bind_eq_some.mp h9
  split at h10 <;> try contradiction
  rename_i out a b finish err_
  obtain ⟨mask_,done⟩ := allowed h10
  cases done
  have pair : either l r (.reg first) (.reg j) := by
    change ((l == .reg first && r == .reg j) || (l == .reg j && r == .reg first)) = true at match_
    simpa [either] using match_
  have maskpair : either a b (.reg i) (.lit (mask w)) := by
    change ((a == .reg i && b == .lit (mask w)) || (a == .lit (mask w) && b == .reg i)) = true at mask_
    simpa [either] using mask_
  subst op
  exact ⟨next,join,last,initial,small,count,input,again,distinct,disjoint,
    ⟨_,step1⟩,⟨_,step2⟩,⟨_,_,pair,_,step3⟩,⟨_,_,maskpair,_,step4⟩⟩

end ViveProofs.Renderer.Rotation
