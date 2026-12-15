-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.PatternSteps
import Vive.Core.Optimize.WordUpdate

/-! Batch the straight-line prefix of a byte-copy loop with two exit tests.
    The destination test runs after the store, so it wins when both cursors
    reach their limits on the same iteration. -/
namespace Vive.Core.BoundedCopy

structure Loop (p : CheckedProc) (head : Nat) where
  src : Nat
  dst : Nat
  read : Nat
  written : Nat
  byte : Nat
  readStop : Arg
  writeStop : Arg
  readExit : Nat
  writeExit : Nat
  postTest : Nat
  distinct : [read, written, byte].Nodup
  stable : ∀ i ∈ [read, written, byte], readStop ≠ .reg i ∧ writeStop ≠ .reg i
  path : ∃ load store first second loadNo storeNo,
    p.code[head]? = some (.step (.cmp .lt (.reg read) readStop) load readExit) ∧
    p.code[load]? = some (.step (.byteLoad byte src (.reg read) .u8) store loadNo) ∧
    p.code[store]? = some (.step (.byteStore dst (.reg written) (.reg byte) .u8) first storeNo) ∧
    WordUpdate.Pair p first second postTest read written 1 1 ∧
    p.code[postTest]? = some (.step (.cmp .lt (.reg written) writeStop) head writeExit)

def find? (p : CheckedProc) (head : Nat) : Option (Loop p head) := do
  let ⟨.step (.cmp .lt (.reg read) readStop) load readExit, header⟩ ← p.instruction? head | none
  let ⟨.step (.byteLoad byte src (.reg i) .u8) store loadNo, readAt⟩ ← p.instruction? load | none
  let ⟨.step (.byteStore dst (.reg written) (.reg value) .u8) first storeNo, writeAt⟩ ← p.instruction? store | none
  let a ← WordUpdate.read? p first
  let b ← WordUpdate.read? p a.yes
  let ⟨.step (.cmp .lt (.reg j) writeStop) back writeExit, testAt⟩ ← p.instruction? b.yes | none
  if shape : i = read ∧ value = byte ∧ j = written ∧ back = head then
    let updates ← a.pair? b read written 1 1
    if live : [read,written,byte].Nodup ∧
        ∀ k ∈ [read,written,byte], readStop ≠ .reg k ∧ writeStop ≠ .reg k then
      return ⟨src,dst,read,written,byte,readStop,writeStop,readExit,writeExit,b.yes,live.1,live.2,by
        obtain ⟨rfl,rfl,rfl,rfl⟩ := shape
        exact ⟨load,store,first,a.yes,loadNo,storeNo,header,readAt,writeAt,updates.down,testAt⟩⟩
  none

structure Site (p : CheckedProc) where
  head : Nat
  loop : Loop p head

/-- Use the smaller of each view size and loop limit as the corresponding
    stop. Every earlier pair of indices takes the original load and store.
    At the endpoint a limit is reached or the next scalar access can refuse. -/
theorem prefix_exits {i j readStop writeStop : Nat} (hr : i < readStop) (hw : j < writeStop) :
    let n := min (readStop-i) (writeStop-j)
    0 < n ∧ (∀ k < n, i+k < readStop ∧ j+k < writeStop) ∧
    i+n ≤ readStop ∧ j+n ≤ writeStop ∧ (j+n = writeStop ∨ i+n = readStop) := by
  dsimp
  by_cases first : readStop-i ≤ writeStop-j
  · rw [Nat.min_eq_left first]
    exact ⟨by omega, fun k h => ⟨by omega, by omega⟩, by omega, by omega, Or.inr (by omega)⟩
  · rw [Nat.min_eq_right (by omega)]
    exact ⟨by omega, fun k h => ⟨by omega, by omega⟩, by omega, by omega, Or.inl (by omega)⟩

end Vive.Core.BoundedCopy

