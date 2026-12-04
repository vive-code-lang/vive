-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.WordOp.Inline
import ViveProofs.CoreSyntax.StorageOp.Compact.Checked
import ViveProofs.CoreSyntax.StorageOp.Bytes.Checked
import ViveProofs.CoreSyntax.StorageOp.Bytes.Lexical
import ViveProofs.CoreSyntax.StorageOp.Arrays.Checked
import ViveProofs.CoreSyntax.StorageOp.Arrays.Lexical
import ViveProofs.CoreSyntax.StorageOp.ReferenceOp.Checked
import ViveProofs.CoreSyntax.StorageOp.ReferenceOp.Lexical
import ViveProofs.CoreSyntax.StorageOp.Data.Checked
import ViveProofs.CoreSyntax.StorageOp.Data.Lexical

/-! The explicit branches of the ordinary resolver are
    organized by their physical grammar section. -/
namespace ViveProofs.CoreSyntax.StorageOp.Resolver
open Vive.Core
open Check (OperandScope resolveOp)

inductive SectionId where
  | word | compact | bytes | arrays | reference | data
  deriving DecidableEq

def catalog : List SectionId := [.word,.compact,.bytes,.arrays,.reference,.data]

def SectionId.rule : SectionId → Section
  | .word => wordOps
  | .compact => bufferOps
  | .bytes => byteOps
  | .arrays => arrayOps
  | .reference => referenceOps
  | .data => dataOps

def SectionId.meaning (rs : List Record) (s : OperandScope) : SectionId → List String → Op → Prop
  | .word => WordOp.Primitive s
  | .compact => Compact.Meaning s
  | .bytes => Bytes.Meaning s
  | .arrays => Arrays.Meaning rs s
  | .reference => ReferenceOp.Meaning rs s
  | .data => Data.Meaning rs s

theorem SectionId.checked (c : SectionId) (h : Active c.rule k) :
    resolveOp p s (k::args) = .ok op ↔ c.meaning p.records s (k::args) op := by
  cases c with
  | word => exact WordOp.primitive_iff h
  | compact => exact Compact.checked_iff h
  | bytes => exact Bytes.checked_iff h
  | arrays => exact Arrays.checked_iff h
  | reference => exact ReferenceOp.checked_iff h
  | data => exact Data.checked_iff h

theorem SectionId.tagged (c : SectionId) (h : c.meaning rs s ws op) : Tagged c.rule ws := by
  cases c with
  | word => exact WordOp.primitive_tagged h
  | compact => exact Compact.tagged h
  | bytes => exact Bytes.tagged h
  | arrays => exact Arrays.tagged h
  | reference => exact ReferenceOp.tagged h
  | data => exact Data.tagged h

theorem SectionId.lexical_on (c : SectionId) (names : NamesOn s ws) (env : NominalNames rs) (h : c.meaning rs s ws op) : Form ws := by
  cases c with
  | word => exact WordOp.primitive_form_on names h
  | compact => exact Compact.lexical_on names h
  | bytes => exact Bytes.lexical_on names h
  | arrays => exact Arrays.lexical_on names env.fields h
  | reference => exact ReferenceOp.lexical_on names env.fields h
  | data => exact Data.lexical_on names env h

theorem SectionId.lexical (c : SectionId) (names : Names s) (env : NominalNames rs) (h : c.meaning rs s ws op) : Form ws :=
  SectionId.lexical_on c (names.on _) env h

def ActiveCommand (k : String) := ∃ c ∈ catalog, Active c.rule k

instance : Decidable (ActiveCommand k) := by unfold ActiveCommand; infer_instance

def Inline (rs : List Record) (s : OperandScope) (ws : List String) (op : Op) :=
  ∃ c : SectionId, c.meaning rs s ws op

theorem Inline.read (h : Inline p.records s ws op) : resolveOp p s ws = .ok op := by
  obtain ⟨c,m⟩ := h
  obtain ⟨_,_,rfl,t⟩ := c.tagged m
  exact (c.checked t).mpr m

end ViveProofs.CoreSyntax.StorageOp.Resolver
