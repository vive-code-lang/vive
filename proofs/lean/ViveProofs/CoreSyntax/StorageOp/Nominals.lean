-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Selection
import ViveProofs.CoreSyntax.StorageOp.Object.Bounds
import ViveProofs.CoreSyntax.StorageOp.Sparse.Checked
import ViveProofs.Objects.Inspection
import ViveProofs.CoreSyntax.Physical.Nominal.Properties

/-! Frontend admission supplies the names and positive alignments
    required by the instruction grammar and object projections. -/
namespace ViveProofs.CoreSyntax.StorageOp
open Vive.Frontend (declarations)
open Physical.Nominal (Source)

private theorem named (h : Physical.Nominal.Read scope raw out) (plain : out.cases = []) (mem : f ∈ out.fields) : Header.Name f.name := by
  cases h with
  | interface _ v => obtain ⟨_,_,_,_,_,rfl⟩ := v; cases mem
  | data _ _ _ layout =>
    cases layout with
    | variant _ arms => exact (arms.nonempty (List.map_eq_nil_iff.mp plain)).elim
    | product _ items _ =>
      obtain ⟨_,_,slot,⟨decl,_,_⟩,eq,_⟩ := items.origin mem
      rw [←eq]
      obtain ⟨_,_,_,_,_,_,_,_,name,_,_,rfl⟩ := decl
      exact name.1

theorem fields (h : declarations ms = .ok out) : FieldsNamed out.program.records := by
  obtain ⟨_,scope⟩ := Physical.Nominal.collection h
  intro r m plain f value
  obtain ⟨_,_,_,_,_,_,read⟩ := scope.member_iff.mp m
  exact named read plain value

private theorem head (h : Source path ln raw) : Header.Symbol raw.name := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,form,_,rfl⟩ := h
  exact form.2.1

private theorem alternatives (read : Physical.Nominal.Read scope raw r) : ∀ arm ∈ r.cases, Header.Name arm.1 := by
  intro arm m
  cases read with
  | interface _ v => obtain ⟨_,_,_,_,_,rfl⟩ := v; cases m
  | data _ _ _ layout =>
    cases layout with
    | product => cases m
    | variant _ choices =>
      obtain ⟨_,_,each,_⟩ := choices
      obtain ⟨a,member,rfl⟩ := List.mem_map.mp m
      obtain ⟨_,_,_,_,tag,_⟩ := each.right member
      exact tag

private theorem product (h : Physical.Nominal.Read scope raw r) (host : r.isHostView) : r.cases = [] := by
  cases h with
  | interface _ v => obtain ⟨_,_,_,_,_,rfl⟩ := v; rfl
  | data _ _ _ layout => cases layout <;> first | rfl | contradiction

theorem nominalNames (h : declarations ms = .ok out) : NominalNames out.program.records := by
  obtain ⟨_,rows⟩ := Physical.Nominal.collection h
  refine ⟨fields h,?_,?_,?_⟩
  all_goals intro r m
  all_goals obtain ⟨_,_,_,_,_,src,read⟩ := rows.member_iff.mp m
  · rw [(Physical.Nominal.identity read).1]; exact head src
  · exact alternatives read
  · exact product read

namespace Object
open Vive.Core
open ObjectShape (selectWindow)

theorem positive (h : Vive.Frontend.declarations ms = .ok out) : Positive out.program.records := by
  obtain ⟨_,scope⟩ := Physical.Nominal.collection h
  intro r m
  obtain ⟨_,_,_,_,_,_,read⟩ := scope.member_iff.mp m
  cases e : r.alignment with
  | none => decide
  | some n =>
    obtain ⟨_,_,_,_,_,k,rfl⟩ := read.alignment e
    exact Nat.two_pow_pos k

theorem frontend_iff (h : Vive.Frontend.declarations ms = .ok out) :
    selectWindow out.program.records t goal labels = .ok p ↔
      p.path = labels ∧ Geometry out.program.records t goal labels p :=
  positive_iff (positive h)

theorem admitted_law (linked : Vive.Frontend.declarations ms = .ok out)
    (read : ObjectShape.ofType out.program.records t = .ok shape) : Objects.Law shape :=
  Objects.lawful (alignment (positive linked) (ObjectShape.ofType_describes read))

end Object

namespace Sparse
open Vive.Core.Check (resolveOp)

theorem frontend_iff (r : Ebnf.StorageOp.Link g) (linked : Vive.Frontend.declarations ms = .ok out)
    (tag : Prefix "slots." k) (names : Names s) :
    resolveOp out.program s (k::args) = .ok op ↔ Ebnf.Accepts g (.ref "storage-slot-op") (k::args) ∧
      Meaning out.program.records s (k::args) op :=
  syntax_iff r tag names (fields linked)

end Sparse

end ViveProofs.CoreSyntax.StorageOp
