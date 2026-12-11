-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Resolve.Opcode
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

/-- Numeric and protocol routes occupy separate namespaces in the
    grammar. Bank commands have their own instruction reader. -/
def CatalogName (key : String) (group : Vive.Source.StorageOp.Group) :=
  (group = .integer ↔ root key = "int") ∧ (group = .lane ↔ root key = "lane") ∧
  (group = .float ↔ root key = "fp") ∧ (Vive.Std.Library.resolve (root key)).isOk = false ∧ key ∉ banks

instance : Decidable (CatalogName k group) := by unfold CatalogName; infer_instance

theorem catalogName (hit : Vive.Source.StorageOp.group? k = some group) : CatalogName k group := by
  have known : ∀ s ∈ Vive.Source.StorageOp.sections, ∀ f ∈ s.families, ∀ key ∈ f.verbs, CatalogName key s.group := by
    decide +kernel
  obtain ⟨s,hs,rfl,f,hf,hk⟩ := Vive.Source.StorageOp.group_mem hit
  exact known s hs f hf k hk

theorem float_root (hit : key.startsWith "fp.") : root key = "fp" := by
  obtain ⟨_,eq⟩ := (Text.startsWith_iff ..).mp hit
  unfold root
  rw [eq]
  rfl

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

theorem float (h : Direct key) : key.startsWith "fp." = false :=
  Bool.eq_false_iff.mpr fun yes => h.2.2.1 (float_root yes)

theorem ordinary (h : Direct k) : Check.resolveOp p s (k::xs) = Check.resolveOrdinaryOp p s (k::xs) := by
  cases hit : Vive.Source.StorageOp.group? k with
  | none =>
    have lib := h.2.2.2.1
    rw [←root_iff] at lib
    have skip : ["save","restore","copy","views","cleanup"].contains k = false :=
      Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp h.2.2.2.2)
    cases xs <;> simp only [Check.resolveOp,hit,h.float,lib,skip,List.headD_cons,
      Bool.and_false,Bool.false_eq_true,↓reduceIte,pure_bind]
  | some kind =>
    obtain ⟨int,lane,fp,_⟩ := catalogName hit
    cases kind <;> first
      | exact (h.1 (int.mp rfl)).elim
      | exact (h.2.1 (lane.mp rfl)).elim
      | exact (h.2.2.1 (fp.mp rfl)).elim
      | simp only [Check.resolveOp,hit,List.headD_cons]

end Direct
end ViveProofs.CoreSyntax.StorageOp
