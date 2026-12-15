-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed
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
  if h : ∀ b : Fin 256, m.accepts ⟨b⟩ = t.accepts ⟨b⟩ then
    return ⟨m, fun x => h x.toFin⟩
  else none

def word (a b c d e f g h : BitVec 8) : BitVec 64 := a ++ b ++ c ++ d ++ e ++ f ++ g ++ h
def broadcast (x : BitVec 8) := word x x x x x x x x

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

/-- Only the cursor and the byte change on a successful lap. The original
    comparison, failing load, and multibyte or other exits stay reachable. -/
def plan? (p : CheckedProc) (s : ByteScan.Source) : Option Plan := do
  guard (s.view != s.cursor && s.view != s.value)
  let (test,latch,mismatch,bumpFirst) ← match ByteScan.bump? p s.cursor s.next with
    | some cond => do
      let (test,_,miss) ← ByteScan.literalTest? p cond s.value (· == s.head)
      pure (test,cond,miss,true)
    | none => do
      let (test,bump,miss) ← ByteScan.literalTest? p s.next s.value (fun pc => ByteScan.bump? p s.cursor pc == some s.head)
      pure (test,bump,miss,false)
  return ⟨s.head,latch,mismatch,bumpFirst,s.view,s.cursor,s.value,s.limit,test,← certify? test⟩

end Vive.Core.BytePredicateRun
