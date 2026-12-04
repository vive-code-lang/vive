-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Relocate.Model

/-! A direct memmove reads its entire source range as it was before
    the call. The expression holding the last byte also reads the
    initial heap. -/
namespace Vive.C.Views.Relocate

def Job.steady (j : Job) : Prop := if j.down then j.src.toNat ≤ j.dst.toNat else j.dst.toNat ≤ j.src.toNat

def Job.direct (j : Job) : Bool :=
  j.laps != 0 && if j.down then j.src ≤ j.dst && j.dst ≤ j.view.len && j.laps ≤ j.src
    else j.dst ≤ j.src && j.src ≤ j.view.len && j.laps ≤ j.view.len-j.src

def Job.snapshot (j : Job) (initial : Heap) : Nat → Option Sample
  | 0 => some ⟨initial,none⟩
  | i+1 => do
    let state ← j.snapshot initial i
    let b ← j.view.load? initial (j.address j.src i)
    let m ← j.view.store? state.heap (j.address j.dst i) b
    return ⟨m,some b⟩

def Job.last (j : Job) := if j.down then j.src-j.laps else (j.src+j.laps)-1

end Vive.C.Views.Relocate
