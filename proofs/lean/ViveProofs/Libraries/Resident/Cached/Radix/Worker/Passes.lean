-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Radix.Worker.Result
import ViveProofs.Libraries.Resident.Cached.Radix.Worker.Histogram

namespace ViveProofs.Libraries.Resident.Cached.Radix

open Vive.Core Reference Library IndexedSort

namespace Worker

open Stable (Indices Plan IndexMap)
open KeySort (Rows)

def Pass (p : Checked) (pol : RunPolicy) (q : CheckedProc) (v : Rows) (orig : Indices) (m : Memory) (shift : Nat) (P : Post) :=
  ∀ a b src t, Arena v.n a b orig t src → Ranked (part (words v) shift) v.n src → ∀ s,
    PC p pol q 20 m (state v a b shift t s) P

variable {shift : Nat} {p : Checked} {pol : RunPolicy} {m : Memory} {P : Post} {v : Rows} {orig : Indices}
  (g : Layout p q) (key : IsWord v) (width : supported v.n) (final_ : Accepts v orig m P)

include g key width final_

omit key width final_ in
private theorem advance (more : Pass p pol q v orig m (shift+8) P)
    (t : Indices) (hold : Arena v.n a b orig t src) (ranked : Ranked (part (words v) (shift+8)) v.n src)
    (s : Bank) : PC p pol q 68 m (state v a b shift t s) P := by
  refine At.compute (g.body.site 68) 13 (add shift 8) rfl (At.jump (g.body.site 69) ?_)
  exact At.rebase (more _ _ _ t hold ranked) rfl

omit key width final_ in
private theorem exchange (r : Round) (more : Pass p pol q r.v r.orig m (r.shift+8) P)
    (ranked : Ranked (part (words r.v) r.shift) r.n r.src) : r.EndAt p pol q m P := by
  intro t hold out s
  have sorted := ranked.pass (next r.low) (show Scattered r.d r.n r.src (chunk t r.b) from out)
  refine At.write (g.body.site 65) 19 r.b.toUInt64 rfl ?_
  refine At.write (g.body.site 66) 12 r.a.toUInt64 rfl ?_
  refine At.write (g.body.site 67) 11 r.b.toUInt64 rfl ?_
  exact At.rebase (advance g more t hold.flip sorted) rfl

omit final_ in
private theorem check (lt : shift < 64) (more : Pass p pol q v orig m (shift+8) P)
    (t : Indices) (hold : Arena v.n a b orig t src) (ranked : Ranked (part (words v) shift) v.n src)
    (s : Bank) : PC p pol q 21 m (state v a b shift t s) P := by
  let val := variation (words v) v.n
  have fits : byte shift val < UInt64.size := Nat.lt_trans (byte_bound lt) (by decide)
  refine At.compute (g.body.site 21) 15 (shifting val shift) rfl ?_
  refine At.compute (g.body.site 22) 14 (byte_reg shift val) rfl ?_
  refine testEq (g.body.site 23) rfl rfl fits (show 0 < UInt64.size by decide) ?_ ?_
  · intro zero
    exact At.rebase (advance g more t hold (ranked.skip (next lt) (skip_iff.mp zero))) rfl
  · intro _
    let r : Round := ⟨v,width,key,a,b,orig,src,shift,lt,ranked.toPlan⟩
    exact At.rebase (prepare g r (exchange g r more ranked) t hold) rfl

theorem passes (k : Nat) (le : k ≤ 8) : Pass p pol q v orig m (8*k) P := by
  intro a b src t hold ranked s
  refine At.lt (g.body.site 20) (show 8*k < UInt64.size by unfold UInt64.size; omega)
    (show 64 < UInt64.size by decide) rfl rfl ?_ ?_
  · intro lt
    change 8*k < 64 at lt
    exact check g key width lt (passes (k+1) (by omega)) t hold ranked s
  · intro no
    change ¬8*k < 64 at no
    have eq : k = 8 := by omega
    subst k
    exact deliver g key width final_ t hold ranked s
termination_by 8-k

end Worker

end ViveProofs.Libraries.Resident.Cached.Radix
