-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Runtime.Bindings
import ViveProofs.Renderer.Copying.Words

/-! Every stage of vv_owner_from. An empty input produces an
empty descriptor. For a nonempty input the byte-count test precedes
malloc and all copying precedes publication. -/
namespace ViveProofs.ABI.Mapped.Owners.Header

open Vive.C.Scalar (Expr Lookup truth)
open Vive.C.Mapped.Owners (Allocator Ledger Flavor Buffer)
open Vive.C.Mapped.Owners.Runtime
open Renderer.Workers (WordVal word_cast)
variable {n : UInt64} {o p : Bool}

open Vive.C.Mapped.Owners (limit ask create issue supplied fromWords)

private theorem present_ : flag (inputs n p) Expected.count = some (decide (n.toNat ≠ 0)) :=
  nonempty (n := n) (o := false) (p := p)

private theorem high : flag (inputs n p) Expected.sizeRefusal = some (decide (limit < n.toNat)) :=
  tooLarge (n := n) (o := false) (p := p)

private theorem failure : flag (inputs n p) (.unary .logicalNot Expected.data) = some (!p) := by
  cases p <;> rfl

private theorem len : unsigned (inputs n p) Expected.count = some n.toNat := rfl

private theorem sized (fit : n.toNat ≤ limit) : n.toNat*8 ≤ 2^64-1 := by
  unfold limit at fit
  omega

private theorem bytes (fit : n.toNat ≤ limit) : unsigned (inputs n p) Expected.bytes = some (n.toNat*8) := by
  have count : WordVal (inputs n p) Expected.count n := rfl
  have unit_ : WordVal (inputs n p) Expected.width 8 := rfl
  have eq := (Renderer.eval_binary .mul count unit_).trans (Renderer.Words.mul _ _)
  have safe := sized fit
  have represent : n.toNat*8 < 2^64 := by omega
  rw [unsigned,Expected.bytes,eq]
  simp [Renderer.Words.number,UInt64.toNat_mul,Nat.mod_eq_of_lt represent]
  omega

theorem supply (alloc : Allocator) (book : Ledger) (n : UInt64) (xs : Array UInt64) :
    Expected.supply.run Vive.C.Copying.expected alloc book n xs = fromWords alloc book n xs := by
  have ready : flag (inputs n false) Expected.supply.nonempty = some (decide (n.toNat ≠ 0)) := present_
  have refuse : flag (inputs n false) Expected.supply.tooLarge = some (decide (limit < n.toNat)) := high
  have end_ (p : Bool) : unsigned (inputs n p) Expected.supply.length = some n.toNat := len
  have fails (p : Bool) : flag (inputs n p) Expected.supply.failed = some (!p) := failure
  simp only [Supply.run,ready,refuse,fails,end_,guard,fromWords,create]
  by_cases empty : n.toNat = 0
  · simp [empty,ask,publish,supplied,Vive.C.Mapped.Owners.fresh]
  by_cases over : limit < n.toNat
  · simp [empty,over]
  have fit := Nat.le_of_not_gt over
  have extent : unsigned (inputs n false) Expected.supply.bytes = some (n.toNat*8) := bytes fit
  have space : (xs.extract 0 n.toNat).size * 8 ≤ 2^64-1 := by
    have h := sized fit
    rw [Array.size_extract]
    omega
  rw [extent,Renderer.Copying.words (xs.extract 0 n.toNat) space]
  simp only [empty,over,↓reduceIte,decide_false]
  obtain ⟨ok,l⟩ := ask alloc book .copy n.toNat
  cases ok
  · simp [empty]
  by_cases enough : n.toNat ≤ xs.size
  · simp [empty,enough,Nat.not_lt.mpr enough,Nat.min_eq_left enough,publish,supplied]
  · simp [empty,enough,Nat.lt_of_not_ge enough]

end ViveProofs.ABI.Mapped.Owners.Header
