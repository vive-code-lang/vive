-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Exchange.Memory

/-! The sparse membership guard and the size_t loop run before their
respective lvalues are dereferenced. A failed test returns the original
heap. The loop binds lo and n once and advances k to floor(n/2). -/
namespace Vive.C.Exchange

def iter (step : Nat → σ → Option σ) : σ → Nat → Nat → Option σ
  | s,_,0 => some s
  | s,k,n+1 => do iter step (← step k s) (k+1) n

def locals (s : WordStore) (lo width k : Nat) : WordStore
  | .name "lo" => some lo.toUInt64
  | .name "n" => some width.toUInt64
  | .name "k" => some k.toUInt64
  | p => s p

def Body.run (s : WordStore) (h : Heap β) : Body → Option (Heap β)
  | .single actions => perform s h actions
  | .reverse a b actions => do
    let lo := (← word s a).toNat
    let n := (← word s b).toNat
    iter (fun k mem => perform (locals s lo n k) mem actions) h 0 (n/2)

def Block.run (b : Block) (s : WordStore) (live : Presence) (h : Heap β) : Option (String × Heap β) := do
  if ← b.guard_.eval s live then return (b.yes,← b.body.run s h)
  return (b.no,h)

theorem indices (fits : first+width ≤ len_) (turn : k < width/2) :
    first ≤ first+k ∧ first+k < first+width-1-k ∧ first+width-1-k < first+width ∧
      first+width-1-k < len_ ∧ k+1 ≤ width/2 := by omega

theorem endpoints (s : WordStore) (turn : k < n/2) :
    Reads (locals s i n k) low (i+k).toUInt64 ∧ Reads (locals s i n k) high (i+n-1-k).toUInt64 := by
  simp [Reads,low,high,add,sub,loopLo,loopN,loopK,load,word,locals,UInt64.ofNat_add,UInt64.ofNat_sub,
    show 1 ≤ i+n by omega,show k ≤ i+n-1 by omega]

end Vive.C.Exchange
