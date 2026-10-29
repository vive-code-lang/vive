import Vive.Values.Optimize.WordCircuit.Execute

/-! Match the fixed 80-round word circuit of the SHA-1 compressor used by
    DefraDB UUIDv5. All five chaining words, the untouched length and the
    final sixteen schedule words form the observable result. -/
namespace Vive.Std.Sha1

open Vive.Values Vive.Values.WordCircuit

private def rotateLeft (x : Word) (amount : Nat) : Build Word := do
  let left ← binary .shl x (← literal amount.toUInt64)
  let right ← binary .shr x (← literal (32 - amount).toUInt64)
  truncate (← binary .bor left right)

private def schedule (ring : Array Word) (i : Nat) : Build Word := do
  let a ← binary .xor ring[i%16]! ring[(i-3)%16]!
  let b ← binary .xor a ring[(i-8)%16]!
  rotateLeft (← binary .xor b ring[(i-14)%16]!) 1

private def mix (i : Nat) (b c d : Word) : Build (Word × UInt64) := do
  if i < 20 then
    let selected ← binary .band (← binary .xor c d) b
    return (← binary .xor selected d, 0x5a827999)
  if 40 ≤ i && i < 60 then
    let either ← binary .band (← binary .bor b c) d
    return (← binary .bor either (← binary .band b c), 0x8f1bbcdc)
  return (← binary .xor (← binary .xor b c) d, if i < 40 then 0x6ed9eba1 else 0xca62c1d6)

private def compression (memory : Array Word) : Build (Array Word) := do
  let mut state := memory.extract 0 5
  let mut ring := memory.extract 7 23
  for i in [:80] do
    let j := i%16
    if i ≥ 16 then ring := ring.set! j (← schedule ring i)
    let (f,k) ← mix i state[1]! state[2]! state[3]!
    let sum ← binary .add (← rotateLeft state[0]! 5) f
    let sum ← binary .add sum state[4]!
    let sum ← binary .add sum (← literal k)
    let next ← truncate (← binary .add sum ring[j]!)
    state := #[next,state[0]!,← rotateLeft state[1]! 30,state[2]!,state[3]!]
  let mut out := memory
  for i in [:5] do out := out.set! i (← truncate (← binary .add state[i]! memory[i]!))
  for i in [:16] do out := out.set! (7+i) ring[i]!
  return out

def isCompression (program : Checked) (proc : CheckedProc) (loads : Nat := initialWordLoads proc) : Bool :=
  loads == 5 && matchesFixedKernel program proc 23 32768 compression

end Vive.Std.Sha1
