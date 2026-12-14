-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.StorageOps
import ViveProofs.Grammar.ByteLiterals
import ViveProofs.CoreSyntax.StorageOp.Words
import ViveProofs.CoreSyntax.Physical.Bytes.Layouts

/-! Each argument occupies one physical word. Its role fixes the
    lexical category, including the widths used for integer shifts,
    packed lanes, and byte-order selection. -/
namespace ViveProofs.CoreSyntax.StorageOp
open Vive.Core (ByteLayout)
open Header (Name)

def Layout (s : String) := ∃ l : ByteLayout, s = l.spelling

instance : Decidable (Layout s) := by
  apply decidable_of_iff ((ByteLayout.parse s).isOk)
  simp only [Layout,←Physical.Bytes.layout_iff]
  cases ByteLayout.parse s <;> simp [Except.isOk,Except.toBool]

def laneWidths := ["8","16","32"]
def widths := ["8","16","32","64"]

export Vive.Source.StorageOp (Role)

def _root_.Vive.Source.StorageOp.Role.valid : Role → String → Prop
  | .name, s => Name s
  | .tag, s => OperandName s
  | .word, s => Word s
  | .place, s => Place s
  | .view, s => Place s ∨ ∃ bs, Grammar.ByteLiterals.Literal s bs
  | .integer, s => Word s ∨ Negative s
  | .width, s => s ∈ widths ∨ Extent s
  | .lane, s => s ∈ laneWidths ∨ Extent s
  | .truth, s => s ∈ ["true","false"]
  | .member, s => Member s
  | .layout, s => Layout s

namespace Role
export Vive.Source.StorageOp.Role (name tag place word integer width lane truth member layout view valid)
end Role

local instance : Decidable (∃ bs, Grammar.ByteLiterals.Literal s bs) :=
  decidable_of_iff _ Grammar.ByteLiterals.decoded

instance : Decidable (Role.valid k s) := by cases k <;> simp only [Role.valid] <;> infer_instance

end ViveProofs.CoreSyntax.StorageOp
