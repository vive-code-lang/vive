-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Slices

/-! A split point remains in range after removing an earlier prefix.
    Use checked endpoint comparisons and the equality of repeated
    length measurements to recover this relative bound. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.IR Core.Reference
namespace Subregion

private abbrev below (s : State) (x y : Term) := PLift (s.facts.entails ⟨.atMost,x,y⟩)

private def ordered (s : State) (x y : Term) : Option (below s x y) := do
  if let some h := s.facts.prove ⟨.atMost,x,y⟩ then return h
  for (_,t) in s.sizes do
    if let some a := s.facts.prove ⟨.atMost,x,t⟩ then
      if let some b := s.facts.prove ⟨.atMost,t,y⟩ then
        return ⟨fun v h => Nat.le_trans (a.down v h) (b.down v h)⟩
  none

private def relative (s : State) : (x y : Term) → Option (below s x y)
  | .bin .sub hi lo,.bin .sub stop start => do
    let same ← s.facts.prove ⟨.equal,lo,start⟩
    let one ← ordered s lo hi
    let two ← ordered s hi stop
    return ⟨fun v h => by
      have a : lo.eval v ≤ hi.eval v := UInt64.le_iff_toNat_le.mpr (one.down v h)
      have b : (hi.eval v).toNat ≤ (stop.eval v).toNat := two.down v h
      have e := UInt64.toNat_inj.mp (same.down v h)
      have k : lo.eval v ≤ stop.eval v := UInt64.le_iff_toNat_le.mpr (Nat.le_trans (one.down v h) b)
      simp only [Test.holds,WordRelation.holds,Term.eval,Bin.eval,←e,UInt64.toNat_sub_of_le _ _ a,UInt64.toNat_sub_of_le _ _ k]
      omega⟩
  | _,_ => none

def compare {q : CheckedProc} {s : State} (loc : q.code[pc]? = some (.step (.cmp .le a b) y n)) : Result (Move q pc s) := do
  let ⟨x,_⟩ ← s.bank.operand a
  let ⟨z,_⟩ ← s.bank.operand b
  if let some proof := ordered s x z <|> relative s x z then
    let m ← Move.compare (s := s.assume ⟨.atMost,x,z⟩) loc
    return ⟨m.children,fun hv => m.valid (hv.assume (proof.down _ hv.facts))⟩
  Move.compare loc

end Subregion

end Vive.Compiler.Correspondence.Lexical
