-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeKeys.Bounds.Loop

/-! If the logical sequence wraps, the first key of the second
    run determines which run contains the partition boundary. -/
namespace ViveProofs.Libraries.Authored.DequeKeys.Bounds
open Vive.Core Reference Library IndexedSort
open Slices.Bounds (Side)
variable (g : Worker rs p q ty) (r : Query g.key) (side : Side)

private def measured (s : Bank) : Bank
  | 0 => ref r.ring.value | 1 => ref r.needle | 2 => word side.limit
  | 4 => ref r.ring.storage | 6 => none | 12 => reg r.ring.first
  | 13 => reg r.ring.len | 16 => reg r.ring.head | j => s j

private theorem front (h : r.ring.first < r.ring.len → ¬test r side r.ring.first) (s : Bank) :
    At p r.policy q 18 17 r.mem (measured g r side s) (post r side) := by
  have c : Cursor r side 0 r.ring.first :=
    ⟨r.front.logical,by omega,fun asc i hi hin yes => h (by omega) (asc _ i (by omega) hin yes)⟩
  let b := g.body
  refine At.set (b.site 17) r.ring.head.toUInt64 rfl ?_
  refine At.set (b.site 18) 0 rfl ?_
  refine At.set (b.site 19) r.ring.first.toUInt64 rfl ?_
  refine At.set (b.site 20) r.ring.head.toUInt64 rfl ?_
  exact At.rebase (search g r r.front c) rfl

private theorem back (inside : r.ring.first < r.ring.len) (yes : test r side r.ring.first) (s : Bank) :
    At p r.policy q 18 13 r.mem (measured g r side s) (post r side) := by
  have c : Cursor r side r.ring.first r.ring.second := by
    refine ⟨r.back.logical,fun asc i hi => asc i _ (by omega) inside yes,?_⟩
    unfold Collection.Ring.Data.second; omega
  let b := g.body
  refine At.set (b.site 13) 0 rfl ?_
  refine At.set (b.site 14) r.ring.first.toUInt64 rfl ?_
  refine At.bin (b.site 15) (word_sub (Nat.le_of_lt inside)) rfl (At.jump (b.site 16) ?_)
  refine At.set (b.site 20) 0 rfl ?_
  exact At.rebase (search g r r.back c) rfl

private theorem pivot (inside : r.ring.first < r.ring.len) (s : Bank) :
    At p r.policy q 18 7 r.mem (measured g r side s) (post r side) := by
  let b := g.body
  have zero : r.ring.bucket r.ring.first = 0 := r.valid.back 0 (Nat.sub_pos_of_lt inside)
  refine At.set (b.site 7) 0 rfl ?_
  refine r.fetch (b.site 8) inside rfl (by rw [zero]; rfl) ?_
  refine At.set (b.site 9) 1 rfl ?_
  refine g.invoke (b.site 10) (r.all _ inside) r.ready rfl (fun _ => rfl) ?_
  intro v rank
  refine Resident.dropRef (b.site 11) (r.ring.at_ r.ring.first) rfl ?_
  refine At.branch (b.site 12) (v < side.limit) rfl ?_ ?_
  · intro yes
    exact At.rebase (back g r side inside ((Slices.Bounds.earlier_iff rank).mpr yes)) rfl
  · intro no
    exact At.rebase (front g r side (fun _ h => no ((Slices.Bounds.earlier_iff rank).mp h))) rfl

private theorem choose (s : Bank) : At p r.policy q 18 6 r.mem (measured g r side s) (post r side) := by
  have low : r.ring.first ≤ r.ring.len := Nat.min_le_left ..
  have f := r.valid.fits.2.2
  have eq : IR.Cmp.eq.eval r.ring.first.toUInt64 r.ring.len.toUInt64 = decide (r.ring.first=r.ring.len) := by
    apply Bool.eq_iff_iff.mpr
    simp only [IR.Cmp.eval,beq_iff_eq,decide_eq_true_eq,←UInt64.toNat_inj,
      UInt64.toNat_ofNat_of_lt' f,UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt low f)]
  refine At.branch (g.body.site 6) (r.ring.first=r.ring.len) ?_
    (fun same => front g r side (by omega) s) (fun diff => pivot g r side (by omega) s)
  rw [←eq]; rfl

private theorem minimum (xfit : a < 2^64) (yfit : b < 2^64)
    (x : readArg (packed n s) left = .ok a.toUInt64) (y : readArg (packed n s) right = .ok b.toUInt64) :
    runOp pol (packed n s) m (.select .lt dst left right left right) =
      .ok ⟨true,packed n (s.set dst (reg (min a b))),m⟩ := by
  by_cases h : a < b
  · rw [Nat.min_eq_left (Nat.le_of_lt h)]
    simp [runOp,bind,pure,Except.bind,Except.pure,cmp_lt xfit yfit,h,x,y,packed_set,-Array.set!_eq_setIfInBounds]
  · rw [Nat.min_eq_right (Nat.le_of_not_gt h)]
    simp [runOp,bind,pure,Except.bind,Except.pure,cmp_lt xfit yfit,h,x,y,packed_set,-Array.set!_eq_setIfInBounds]

theorem run : Produces p r.policy (Machine.frame q (args r side none)) r.mem (post r side) := by
  let s := ((Bank.empty.set 0 (ref r.ring.value)).set 1 (ref r.needle)).put 2 side.limit
  let b := g.body
  refine Produces.start b (s:=s) (n:=18) ?_ rfl
  refine At.borrow (b.site 0) r.ring.storage rfl ?_
  refine At.write (b.site 1) 13 r.ring.len.toUInt64 rfl ?_
  refine At.write (b.site 2) 11 r.ring.cap.toUInt64 rfl ?_
  refine At.write (b.site 3) 16 r.ring.head.toUInt64 rfl ?_
  refine At.bin (b.site 4) (word_sub r.valid.head_le) rfl ?_
  refine At.write (b.site 5) 12 r.ring.first.toUInt64
    (minimum r.valid.fits.2.2 (Nat.lt_of_le_of_lt (Nat.sub_le ..) r.valid.fits.1) rfl rfl) ?_
  exact At.rebase (choose g r side) rfl

abbrev Named (side : Side) (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) :=
  Slices.Parameter.Wrapped side.limit p q (fun call_ => Worker rs p call_ ty)

def named? (side : Side) (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) :
    Option (Named side rs p q ty) :=
  Slices.Parameter.wrap side.limit p q fun t => inspect rs p t ty

theorem Named.run (named : Named side rs p q ty) (r : Query named.worker.key) :
    ∃ fuel pos, Returns p r.policy fuel (Machine.frame q (r.args none)) r.mem true (r.args (reg pos)) r.mem ∧
      Answer r side pos := by
  obtain ⟨_,_,_,_,ran,pos,rfl,rfl,rfl,answer⟩ := Bounds.run named.worker r side
  obtain ⟨fuel,out⟩ := named.forward (x:=ref r.ring.value) (y:=ref r.needle) ran
  exact ⟨fuel,pos,out,answer⟩

end ViveProofs.Libraries.Authored.DequeKeys.Bounds
