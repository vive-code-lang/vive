-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Probe
import Vive.Core.Reference.Library.Call

/-! The selected home calculation and the shared cyclic walk used
    when placing keys in a fresh or resized backing. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Home
open Machine

private def code : List Instr :=
  [.step (.bin .add 3 (.reg 0) (.lit 1)) 1 1,
   .step (.bin .mulHi 2 (.reg 1) (.reg 3)) 2 2,.ret true]
abbrev Certificate (q : CheckedProc) := PLift (Body q code 1)
def certify? [DecidableEq Instr] (q : CheckedProc) : Option (Certificate q) := body? q code 1

def args [KeyForm K] (n : Nat) (k : K) := #[word (mask n),word (KeyForm.hash k),none]
def output [KeyForm K] (n : Nat) (k : K) := #[word (mask n),word (KeyForm.hash k),word (KeyForm.home n k).toUInt64]

theorem Certificate.locates (c : Certificate q) (fit : n < 2^64) (k : UInt64) :
    Returns p policy 3 (frame q (args n k)) m true (output n k) m := by
  let tmp := word (mask n+1)
  let mid := #[word (mask n),word (digest k),none,tmp]
  let out := #[word (mask n),word (digest k),word (home n k).toUInt64,tmp]
  have mult : runOp policy mid m (.bin .mulHi 2 (.reg 1) (.reg 3)) = .ok ⟨true,out,m⟩ := by
    unfold out
    rw [←home_op fit]
    rfl
  refine ⟨out,?_,rfl⟩
  rw [frame,entry_vacant_locals c.down.vacant]
  calc
    _ = run p policy q m 2 1 mid := step (ok := true) (c.down.site 0) rfl
    _ = run p policy q m 1 2 out := step (c.down.site 1) mult
    _ = _ := ret (c.down.site 2)

/-- A checked home calculation over the resident's cached digest. -/
structure Locates (K : Type) [KeyForm K] (p : Checked) (q : CheckedProc) : Type where
  runs : ∀ {policy m n}, n < 2^64 → (k : K) → Returns p policy 3 (frame q (args n k)) m true (output n k) m

class Select (K : Type) [KeyForm K] where
  read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Locates K p q)

instance : Select UInt64 where
  read? _ q := do
    let c ← certify? q
    return ⟨fun fit key => Certificate.locates c fit key⟩

end Home

/-- Any uniform step over a nonmatching bucket reaches the probe cursor
    after exactly depth iterations. The caller chooses live temporary slots. -/
theorem Table.Valid.approach [KeyForm K] [DecidableEq K] {t : Table K} {k : K} {T : Type} {tmp : T} (v : t.Valid) (sz : Nat) (mk : Nat → T → Slots)
    (skip : ∀ fuel i tmp x, t.at? i = some x → x.key ≠ k →
      ∃ nextTmp, run p policy q m (fuel+sz) site (mk i tmp) =
        run p policy q m fuel site (mk (next t.width i) nextTmp)) :
    ∃ last, run p policy q m (fuel+sz*t.depth k) site (mk (KeyForm.home t.width k) tmp) =
      run p policy q m fuel site (mk (t.cursor k) last) := by
  have walk (j left : Nat) (reach : j+left = t.depth k) (tmp : T) :
      ∃ last, run p policy q m (fuel+sz*left) site (mk (t.pos k j) tmp) =
        run p policy q m fuel site (mk (t.cursor k) last) := by
    induction left generalizing j tmp with
    | zero => have : j = t.depth k := by omega
              rw [this]; exact ⟨tmp,rfl⟩
    | succ left ih =>
      obtain ⟨x,hit,ne⟩ := Table.before (show j < t.depth k by omega)
      obtain ⟨nextTmp,e⟩ := skip (fuel+sz*left) _ tmp x hit ne
      have lt := Table.inside hit
      have bound := v.depth_lt (by omega) k
      rw [Table.pos_succ (show j+1 < t.width by omega)] at e
      obtain ⟨last,rest⟩ := ih (j+1) (by omega) nextTmp
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact ⟨last,e.trans rest⟩
  simpa only [Table.start] using walk 0 (t.depth k) (Nat.zero_add _) tmp

end Vive.Core.Reference.Library.WordMap
