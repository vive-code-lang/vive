-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Resolve
import ViveProofs.Text.Prefix
import ViveProofs.Text.Split
import ViveProofs.CoreSyntax.StorageOp.Integer.Opcode

/-! An ordinary opcode skips the numeric and imported library
    namespaces and the five bank operations. Its first component
    is the text preceding its first dot. -/
namespace ViveProofs.CoreSyntax.StorageOp
open Vive.Core

def root (name : String) := String.mk (name.toList.takeWhile (· != '.'))

def banks := ["save","restore","copy","views","cleanup"]

def Direct (k : String) :=
  root k ≠ "int" ∧ root k ≠ "lane" ∧ root k ≠ "fp" ∧
    (Vive.Std.Library.resolve (root k)).isOk = false ∧ k ∉ banks

instance : Decidable (Direct k) := by unfold Direct; infer_instance

theorem root_iff (name : String) : (name.splitOn ".").head! = root name := Text.splitOn_head name '.'

namespace Direct

theorem integer (h : Direct key) : IntFn.parse? key = none := by
  cases e : IntFn.parse? key with
  | none => rfl
  | some fn =>
    have no := h.1
    rw [Integer.parse_iff.mp e] at no
    exfalso; apply no; cases fn <;> rfl

theorem lane (h : Direct key) : IR.LaneOp.parse? key = none := by
  cases e : IR.LaneOp.parse? key with
  | none => rfl
  | some fn =>
    have no := h.2.1
    rw [(IR.LaneOp.parse?_iff ..).mp e] at no
    exfalso; apply no; cases fn <;> rfl

theorem float (h : Direct key) : key.startsWith "fp." = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  apply h.2.2.1
  obtain ⟨_,eq⟩ := (Text.startsWith_iff ..).mp yes
  unfold root; rw [eq]; rfl

theorem ordinary (h : Direct k) : Check.resolveOp p s (k::xs) = Check.resolveOrdinaryOp p s (k::xs) := by
  have lib := h.2.2.2.1
  rw [←root_iff] at lib
  have skip : ["save","restore","copy","views","cleanup"].contains k = false :=
    Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp h.2.2.2.2)
  cases xs <;> simp only [Check.resolveOp,h.integer,h.lane,h.float,lib,skip,List.headD_cons,
    Bool.and_false,Bool.false_eq_true,↓reduceIte,pure_bind]

end Direct
end ViveProofs.CoreSyntax.StorageOp
