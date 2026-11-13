-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.ByteScan

namespace Vive.Core.BytePredicateRun

abbrev Test := ByteScan.Test UInt64

def Test.accepts (t : Test) (byte : BitVec 8) : Bool :=
  t.acceptsWord t.bound byte.toNat.toUInt64

structure Mask where
  bits : BitVec 8
  value : BitVec 8

def Mask.accepts (m : Mask) (x : BitVec 8) : Bool := (x &&& m.bits) == m.value

structure Certificate (t : Test) extends Mask where
  exact : ∀ byte, toMask.accepts byte = t.accepts byte

/-- Start with an accepted byte and flip each bit to propose the fixed bits.
    Check all 256 inputs before replacing the source comparison. -/
def certify? (t : Test) : Option (Certificate t) := do
  let base ← [0#8,255#8,BitVec.ofNat 8 t.bound.toNat].find? t.accepts
  let bits := (List.range 8).foldl (init := 0#8) fun mask i =>
    let bit := BitVec.twoPow 8 i
    if t.accepts (base ^^^ bit) then mask else mask ||| bit
  let m : Mask := ⟨bits,base &&& bits⟩
  if h : Nat.all 256 (fun i _ => m.accepts (.ofNat 8 i) == t.accepts (.ofNat 8 i)) then
    return ⟨m, fun x => by
      let i : Fin 256 := ⟨x.toNat,x.isLt⟩
      rw [Nat.all_eq_finRange_all] at h
      have mem : i ∈ List.finRange 256 := List.mem_ofFn.mpr ⟨i,rfl⟩
      simpa [i] using beq_iff_eq.mp (List.all_eq_true.mp h i mem)⟩
  else none

def word (a b c d e f g h : BitVec 8) : BitVec 64 := a ++ b ++ c ++ d ++ e ++ f ++ g ++ h
def broadcast (x : BitVec 8) := word x x x x x x x x

private theorem append_eq {a c : BitVec n} {b d : BitVec m} :
    a ++ b = c ++ d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have bits := congrArg (fun x : BitVec (n+m) => x.getLsbD (m+i)) h
      have high : ¬ m+i < m := by omega
      have offset : m+i-m = i := by omega
      simpa only [BitVec.getLsbD_append,if_neg high,offset] using bits
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have bits := congrArg (fun x : BitVec (n+m) => x.getLsbD i) h
      simpa [BitVec.getLsbD_append, hi] using bits
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem masked_append (a k x : BitVec n) (b l y : BitVec m) :
    (((a ++ b) &&& (k ++ l)) == (x ++ y)) =
      (((a &&& k) == x) && ((b &&& l) == y)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.and_append,beq_iff_eq,append_eq,Bool.and_eq_true]

/-- A packed comparison holds exactly when every byte takes the continuation.
    The equivalence holds for either ordering of the bytes in a native word. -/
theorem block_exact (m : Certificate t) (a b c d e f g h : BitVec 8) :
    (((word a b c d e f g h &&& broadcast m.bits) == broadcast m.value)) =
      (t.accepts a && t.accepts b && t.accepts c && t.accepts d &&
       t.accepts e && t.accepts f && t.accepts g && t.accepts h) := by
  simp only [← m.exact,Mask.accepts,broadcast,word]
  repeat rw [masked_append]

/-- Combining the differences of independent words preserves the exact test on
    each word. This lets the native compiler vectorize the fixed-size group. -/
theorem group_accepts (mask value : BitVec 64) (words : List (BitVec 64)) :
    words.foldr (fun w rest => ((w &&& mask) ^^^ value) ||| rest) 0 = 0 ↔
      ∀ w ∈ words, w &&& mask = value := by
  induction words with
  | nil => simp
  | cons w ws ih =>
    simp [BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff]
    intro _
    exact ih

structure Plan where
  head : Nat
  latch : Nat
  mismatch : Nat
  bumpFirst : Bool
  view : Nat
  index : Nat
  byte : Nat
  limit : Arg
  test : Test
  mask : Certificate test

private def test? (p : CheckedProc) (byte pc : Nat) (again : Nat → Bool) :
    Option (Test × Nat × Nat) := do
  let (t,yes,no) ← ByteScan.testAt? p pc byte
  let .lit k := t.bound | none
  let takeTrue := again yes
  guard (takeTrue != again no)
  return (⟨t.cmp,k,t.byteOnLeft,takeTrue⟩, if takeTrue then yes else no, if takeTrue then no else yes)

/-- Only the cursor and the byte change on a successful lap. The original
    comparison, failing load, and multibyte or other exits stay reachable. -/
def plan? (p : CheckedProc) (s : ByteScan.Source) : Option Plan := do
  guard (s.view != s.cursor && s.view != s.value)
  let (test,latch,mismatch,bumpFirst) ← match ByteScan.bump? p s.cursor s.next with
    | some cond => do
      let (test,_,miss) ← test? p s.value cond (· == s.head)
      pure (test,cond,miss,true)
    | none => do
      let (test,bump,miss) ← test? p s.value s.next (fun pc => ByteScan.bump? p s.cursor pc == some s.head)
      pure (test,bump,miss,false)
  return ⟨s.head,latch,mismatch,bumpFirst,s.view,s.cursor,s.value,s.limit,test,← certify? test⟩

end Vive.Core.BytePredicateRun
