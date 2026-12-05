-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Numbers.Rows.Code
import ViveProofs.Libraries.Authored.Numbers.Rows.Memory

/-! The loop reads one original field, calls the scalar
    conversion and writes its bounded result. Every scaled
    index fits a word by the preflight equalities. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Numbers.Rows
open Reference Reference.Library

variable {r : Windows} {f : Format} {i : Nat} {t : Scratch}
local notation "m" => r.image f i
local notation "op" => runOp r.policy
theorem test (h : i≤r.count f) : op (r.form f i t) m (.cmp .lt (.reg 10) (.reg 2))=
    .ok ⟨decide (i<r.count f),r.form f i t,m⟩ := by
  rw [←cmp_lt (Nat.lt_of_le_of_lt h (r.count_size f)) (r.count_size f)];rfl
theorem select_ : op (r.form f i t) m (.set 9 (.reg 10))=.ok ⟨true,r.pos f i t,m⟩ := rfl
theorem source (ok : i<r.count f) : op (r.pos f i t) m (scale 12 (!f.small))=.ok ⟨true,r.offset f i t,m⟩ :=
  binary (scaled (!f.small) (Nat.lt_trans ok (r.count_size f))) rfl rfl
theorem fetched (ready : r.ready f) (ok : i<r.count f) :
    op (r.offset f i t) m (.byteLoad 11 1 (.reg 12) f.read)=.ok ⟨true,r.got f i t none,m⟩ :=
  r.load (value:=r.convert f) ready ok rfl rfl
theorem received : op (r.got f i t (r.wrote f i)) m (.set 13 (.reg 14))=.ok ⟨true,r.copied f i t (r.wrote f i),m⟩ := rfl
theorem clear_ : op (r.copied f i t (r.wrote f i)) m (.clear 14)=.ok ⟨true,r.copied f i t none,m⟩ := rfl
theorem dest (ok : i<r.count f) :
    op (r.copied f i t none) m (scale 15 f.small)=.ok ⟨true,r.stored f i,m⟩ :=
  binary (scaled f.small (Nat.lt_trans ok (r.count_size f))) rfl rfl
theorem wrote (ready : r.ready f) (ok : i<r.count f) :
    op (r.stored f i) m (.byteStore 0 (.reg 15) (.reg 13) f.write)=.ok ⟨true,r.stored f i,r.image f (i+1)⟩ :=
  r.store (value:=r.convert f) ready ok (f.stored _) rfl rfl rfl
theorem bump :
    op (r.stored f i) (r.image f (i+1)) (.bin .add 10 (.reg 10) (.lit 1))=
      .ok ⟨true,r.form f (i+1) (r.done f i),r.image f (i+1)⟩ := by
  have eq : IR.Bin.add.eval i.toUInt64 1=(i+1).toUInt64 := by simp [IR.Bin.eval]
  exact binary eq rfl rfl
end Numbers.Rows

end ViveProofs.Libraries.Authored
