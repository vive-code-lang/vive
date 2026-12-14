-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Select.Edge

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Select

variable {w : Window} (g : Layout p q) (accepts : g.range.engine.Accepts w) (valid : w.Valid w.initial)

include accepts valid in
private theorem interior (low : k < w.n) (s : Bank) :
    At p pol q 12 6 m (state w k s) (post w k m) := by
  let count := w.n.toUInt64
  let test := IR.Cmp.lt.eval (count+count) count
  let credit := if test then (18446744073709551615 : UInt64) else count+count
  let req : Search.Request := ⟨0,w.n,k,credit.toNat⟩
  obtain ⟨_,ok,_,_,ran,ys,rfl,rfl,live,permit,selection⟩ :=
    Search.run (c := req) g.range accepts valid ⟨Nat.zero_le _,low⟩ (Nat.le_refl _) credit.toNat_lt
  refine At.set (g.body.site 6) 0 rfl ?_
  refine At.write (g.body.site 7) 8 (count+count) rfl ?_
  refine At.write (g.body.site 8) 8 credit.toNat.toUInt64 ?_ ?_
  · rw [show credit.toNat.toUInt64 = credit from UInt64.ofNat_toNat]
    let b := ((state w k s).put 7 0).put 8 (count+count)
    have a : readArg (packed 12 b) (.reg 8) = .ok (count+count) := rfl
    have n : readArg (packed 12 b) (.reg 2) = .ok count := rfl
    change runOp pol (packed 12 b) m _ = _
    simp only [runOp,bind,Except.bind,a,n]
    unfold credit test
    cases IR.Cmp.lt.eval (count+count) count <;> rfl
  refine At.call g.range.search (g.body.site 9) (·.set 0 (w.root ys)) ran rfl
    (restore_set rfl) ?_
  have result := Result.inside low live permit selection
  cases ok with
  | false => exact At.finish (g.body.site 2) (args w ys k) rfl ⟨ys,rfl,rfl,result⟩
  | true => exact At.finish (g.body.site 10) (args w ys k) rfl ⟨ys,rfl,rfl,result⟩

include accepts valid in
private theorem choose (low : k < w.n) (s : Bank) :
    At p pol q 12 3 m (state w k s) (post w k m) := by
  have size := w.sized
  have edge (ends : k = 0 ∨ k = w.n-1) (b : Bank) :
      At p pol q 12 11 m (state w k b) (post w k m) := by
    refine At.selectEq (g.body.site 11) k.toUInt64 0 2 rfl rfl rfl ?_ ?_
    · intro zero
      have first : k = 0 := (UInt64.toNat_ofNat_of_lt' (Nat.lt_trans low size)).symm.trans (congrArg UInt64.toNat zero)
      exact endpoint g accepts valid low .minimum first b
    · intro nz
      have last : k = w.n-1 := ends.resolve_left (fun z => nz (by simp [z]))
      exact endpoint g accepts valid low .maximum last b
  refine testEq (g.body.site 3) (i := k) (j := 0) rfl rfl (by omega) (by decide) ?_ ?_
  · intro first
    exact edge (.inl first) s
  · intro _
    refine At.bin (g.body.site 4) (Library.word_sub (a := w.n) (b := 1) (by omega)) rfl ?_
    refine testEq (g.body.site 5) (i := k) (j := w.n-1) rfl rfl (by omega) (by omega) ?_ ?_
    · intro last
      exact At.rebase (edge (.inr last)) rfl
    · intro _
      exact At.rebase (interior g accepts valid low) rfl

include accepts valid in
/-- Comparator refusal may follow partial reordering. In every case
    the public buffer is an exact permutation within the child. -/
theorem byOrder (fits : k < UInt64.size) :
    ∃ fuel ok ys, Returns p pol fuel (Machine.frame q (args w w.initial k)) m ok (args w ys k) m ∧ Result w k ok ys := by
  have call_ : Produces p pol (Machine.frame q (args w w.initial k)) m (post w k m) := by
    let b := (w.child w.initial Bank.empty).set 4 (reg k)
    refine Produces.start g.body (n := 12) (s := b) ?_ rfl
    refine At.set (g.body.site 0) w.n.toUInt64 rfl ?_
    refine testLE (g.body.site 1) w.sized fits rfl rfl ?_ ?_
    · intro outside
      exact At.finish (g.body.site 2) (args w w.initial k) rfl
        ⟨w.initial,rfl,rfl,valid,.refused .same,fun _ => .inl (by omega),fun _ => rfl⟩
    · intro inside
      exact At.rebase (choose g accepts valid inside) rfl
  obtain ⟨fuel,ok,_,_,ran,ys,rfl,rfl,result⟩ := call_
  exact ⟨fuel,ok,ys,ran,result⟩

end Select

end ViveProofs.Libraries.Resident
