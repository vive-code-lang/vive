-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Nominals

/-! Name provenance for host members and variant tags.
    Both originate in individual lexical declaration names. -/
namespace ViveProofs.CoreSyntax.StorageOp
open Vive.Core (Record)
open Vive.Frontend (declarations)
open Physical.Nominal (Source)

structure NominalNames (rs : List Record) : Prop where
  fields : FieldsNamed rs
  name : ∀ r ∈ rs, Header.Name r.name
  cases : ∀ r ∈ rs, ∀ arm ∈ r.cases, Header.Name arm.1
  host : ∀ r ∈ rs, r.isHostView → r.cases = []

private theorem head (h : Source path ln raw) : Header.Name raw.name := by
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

end ViveProofs.CoreSyntax.StorageOp
