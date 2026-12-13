-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Search
import ViveProofs.CoreSyntax.Ebnf.Tables.Header
import ViveProofs.CoreSyntax.Ebnf.Tables.Rows
import ViveProofs.CoreSyntax.Physical.Tables.Offsets.Published

/-! The header and each nonempty physical row in a typed payload
    derive the storage-table production. -/
namespace ViveProofs.CoreSyntax.Ebnf.Tables
open Grammar.Rule (ref)
open Physical.Tables (Typed)
open Physical.Tables.Offsets (Has Payload)
open Vive.Source (Declaration)

def Block (g : Grammar.Rules) (hd : List String) (rows : List (List String)) :=
  Accepts g (ref "table-header") hd ∧ ∀ line ∈ rows, Row line

instance : Decidable (Block g hd rows) := inferInstanceAs (Decidable (Accepts _ _ _ ∧ ∀ line ∈ _, Row line))

theorem Rules.table_iff (r : Rules g) : Accepts g (ref "storage-table") ws ↔
    ∃ hd rows, Block g hd rows ∧ ws = hd ++ content rows := by
  rw [reference (r.forms "storage-table" table (by simp [shapes])),sequence]
  simp only [r.body_iff]
  exact ⟨fun ⟨_,_,e,start,lines,ok,shape⟩ => ⟨_,lines,⟨start,ok⟩,by rw [e,shape]⟩,
    fun ⟨hd,lines,⟨start,ok⟩,e⟩ => ⟨hd,_,e,start,lines,ok,rfl⟩⟩

theorem Block.derives (r : Rules g) (b : Block g hd rows) : Accepts g (ref "storage-table") (hd ++ content rows) :=
  r.table_iff.mpr ⟨hd,rows,b,rfl⟩

def present (d : Declaration) := (d.body.toList.map (·.words)).filter (!·.isEmpty)

private theorem payload (h : Payload wd d xs) : ∀ ws ∈ present d, Row ws := by
  intro ws m
  obtain ⟨which,used⟩ := List.mem_filter.mp m
  obtain ⟨line,where_,rfl⟩ := List.mem_map.mp which
  obtain ⟨vs,_,row⟩ := h.1.left where_
  refine ⟨by simpa using used,?_⟩
  intro token included
  obtain ⟨_,entry⟩ := row.member included
  exact value entry

theorem Rules.typed (r : Rules g) (t : Typed path d p) (literal : d.isColumn = false) :
    Block g (Vive.Source.sourceHeader d.header.words) (present d) := by
  obtain ⟨n,wd,form,_,read,_⟩ := t
  rw [literal] at form
  obtain ⟨_,contents,_⟩ := Physical.Tables.Offsets.payload_iff.mp read
  exact ⟨r.header_iff.mpr (simple form),payload contents⟩

theorem Rules.offsets (r : Rules g) (h : Has d n wd idx iw) (out : Physical.Tables.Offsets.Published path d n wd idx iw ps) :
    Block g (Vive.Source.sourceHeader d.header.words) (present d) := by
  obtain ⟨_,content,_⟩ := out
  exact ⟨r.header_iff.mpr (companion h),payload content⟩

end ViveProofs.CoreSyntax.Ebnf.Tables
