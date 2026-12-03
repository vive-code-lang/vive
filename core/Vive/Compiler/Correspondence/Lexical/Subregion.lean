-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Ports

/-! A partition is an interval in the original byte root. A
    nested window lies at its absolute offset when nonempty.
    For an empty interval, its length determines all observations. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
namespace Subregion

structure Basis (root current : ByteView) (lo hi : Nat) : Prop where
  order : lo ≤ hi
  limit : hi ≤ root.length
  extent : current.length.toUInt64.toNat = hi-lo
  region : current.region = root.region
  start : lo < hi → current.start = root.start + lo

structure Piece (root current : ByteView) (lo hi : Nat) : Prop extends Basis root current lo hi where
  size : current.length = hi-lo

theorem initial (b : ByteView) : Basis b b 0 b.length.toUInt64.toNat :=
  ⟨by omega,Nat.mod_le _ _,rfl,rfl,fun _ => rfl⟩

theorem Basis.split (p : Basis root current lo hi) (count : n < 2^64) (fit : i+n ≤ hi-lo) :
    ∃ child, current.window i n = some child ∧ Piece root child (lo+i) (lo+(i+n)) := by
  have room : hi-lo ≤ current.length := by rw [←p.extent]; exact Nat.mod_le _ _
  have h := p.order
  have bound := p.limit
  unfold ByteView.window
  rw [if_neg (by omega)]
  refine ⟨_,rfl,⟨⟨by omega,by omega,?_,p.region,?_⟩,?_⟩⟩
  · change n % 2^64 = _; omega
  · intro positive
    have := p.start (by omega)
    simp [show n ≠ 0 by omega,this,Nat.add_assoc]
  · change n = _; omega

end Subregion

end Vive.Compiler.Correspondence.Lexical
