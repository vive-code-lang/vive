-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Authorship.Template

/-! Projection locates synthesized headers and terminators at
    their source requests. Entries retain their complete maps. -/
namespace ViveProofs.Parser.Family
open Vive.Source (Files Texts)
open Vive.Surface.Frame (RowOrigin ExpandedRow DeclarationFamily DeclarationFamilies FamilyBody)
namespace Authorship
open Diagnostics.Substitution
open Vive.Surface.Frame.Substitution (instantiate)

theorem projected (plan : Projection.Expansion path lines pos prev fs books index stop ys) (live : pos < lines.size)
    (src : (path,text) ∈ texts) (read : CoreSyntax.Comments.Input text lines) : All texts path ys := by
  intro r mem
  have synthetic {i} (hi : i < lines.size) (at_ : r.origin = {number:=i+1}) : Original texts path r := by
    obtain ⟨raw,hit,_⟩ := authored read hi
    exact ⟨text,raw,by rw [at_]; exact src,by rw [at_]; exact hit,
      .inr (.inr (.inr ⟨by rw [at_],lines,pos,prev,fs,books,index,stop,ys,read,plan,mem⟩))⟩
  have ok : Projection.Binds (fun _ => True) index.codes path := by
    intro _ _ _ _ _ d _ _
    cases d <;> simp [Projection.Preserves]
  rcases Projection.row_origin plan ok True.intro mem with hd | ⟨i,hi,eq⟩ | ⟨_,_,schema⟩ | ⟨i,hi,env,k,_,old,entry,derived⟩
  · exact synthetic live (Projection.intro_site hd)
  · exact synthetic hi (by rw [eq]; rfl)
  · obtain ⟨i,hi,eq⟩ := schema.site
    exact synthetic hi eq
  · rcases derived.site.symm with loc | rfl
    · apply synthetic hi
      rw [loc]
      rcases Projection.spelling entry with rfl | ⟨_,_,rfl⟩ <;>
        simp only [Projection.boundRow,(Diagnostics.Substitution.origin {number:=i+1} lines[i] k env "  ").2]
    rcases (Projection.spelling entry).symm with ⟨cells,_,row⟩ | rfl
    · apply synthetic hi
      rw [row]
      simp only [Projection.boundRow,(Diagnostics.Substitution.origin {number:=i+1} lines[i] k env "  ").2]
    let site : RowOrigin := {number:=i+1}
    let segs := Diagnostics.Substitution.plan lines[i] k env "  "
    let out := instantiate site lines[i] k env "  "
    obtain ⟨raw,hit,len⟩ := authored read hi
    have where_ := Diagnostics.Substitution.origin site lines[i] k env "  "
    have mapping : Assembly.Mapping lines[i] site out segs := by
      unfold out; rw [instantiate_eq]
      exact ⟨Assembly.fold_fragment _ _,originals ..,(fold_text segs ⟨"",site⟩).symm,fold_column segs site⟩
    have location : Output.Located text lines[i] site out := ⟨raw,segs,hit.2,len,where_.2,where_.1,mapping⟩
    exact located location (Nat.zero_lt_succ _) rfl src

end Authorship

end ViveProofs.Parser.Family
