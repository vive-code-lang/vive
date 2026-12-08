-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Staged
import ViveProofs.Parser.Family.Projection.Origin
import ViveProofs.Parser.Family.Composed.Binding

/-! A static code projection preserves physical lines, including
    previously declared fields and optional lookup synthesis. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamily DeclarationFamilies)
namespace Lines
open Vive.Source (Line)
namespace Projection
open Parser.Family.Projection (Binds intro row_origin)
open Diagnostics.Substitution (output)

private theorem binds (books : Books codes) : Binds Environment codes path := by
  intro lines r env prev stop d ok step
  cases step with
  | loop _ _ use_ =>
    intro vs hit
    exact selectedColumns _ (selected use_ books ok vs hit) ok
  | staged _ use_ =>
    have valid := directiveValues use_ ok (by intro xs eq; cases eq; exact books)
    cases d with
    | binding key value => exact many (xs:= [(key,value)]) ok (List.forall_mem_cons.mpr ⟨valid,by simp⟩)
    | rows _ _ => exact fun vs hit => selectedColumns _ (valid vs hit) ok

private theorem title {row : ExpandedRow} (input : Written lines.toList) (h : intro path lines pos row) : Single row.text := by
  obtain ⟨types,data,rs,title_,mem⟩ := h
  have seen := words (input.at_ pos)
  have rest : Written ((Vive.Source.tokens lines[pos]!).drop 1) := fun _ m => seen _ (List.mem_of_mem_drop m)
  have kept : Written (Vive.Surface.Frame.CodeProjection.published ((Vive.Source.tokens lines[pos]!).drop 1)) := by
    unfold Vive.Surface.Frame.CodeProjection.published
    split
    · intro key hit
      rcases List.mem_cons.mp hit with rfl | prev
      · decide
      · exact rest _ (List.dropLast_subset _ prev)
    · exact rest
  have head := kept.join (by decide : Single " ")
  unfold Parser.Family.Projection.Intro at title_
  split at title_
  · obtain ⟨labels,plan,rfl⟩ := title_
    have intro_ : Written labels.toList := lookup plan (by
      have front (x : String) (xs : Array String) : (#[x] ++ xs)[0]! = x := by
        rw [getElem!_pos _ _ (by simp; omega),Array.getElem_append_left (by simp)]; rfl
      simpa [Lookup.block,front,Vive.Source.Line.words,Vive.Source.Instruction.words] using namedMacro (words head))
    rw [Array.toList_map] at mem
    obtain ⟨_,hit,rfl⟩ := List.mem_map.mp mem
    exact intro_ _ hit
  · rw [title_] at mem
    cases List.mem_singleton.mp mem
    exact head

private theorem schema {row : ExpandedRow} (input : Written lines.toList)
    (h : Parser.Family.Projection.Schema (Parser.Family.Projection.content lines pos stop) row rest) :
    Single row.text := by
  obtain ⟨head,rows,src,fields⟩ := h
  have original (r : ExpandedRow) (hit : r ∈ head :: rows) : Single r.text := by
    obtain ⟨i,hi,rfl⟩ := Parser.Family.Projection.member (src.symm ▸ hit)
    exact input _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have header := original _ (.head rows)
  split at fields
  · rw [fields.1]
    apply Single.append (Single.append header (by decide : Single " "))
    apply Written.join _ (by decide : Single " ")
    intro word hit
    obtain ⟨r,in_,token⟩ := List.mem_flatMap.mp hit
    exact words (original r (.tail _ (List.takeWhile_subset _ in_))) word token
  · rwa [fields.1]

private theorem leaf {r : ExpandedRow} (raw : Single text) (valid : Environment env)
    (entry : r ∈ (Vive.Surface.Frame.CodeProjection.members grouped
      (Vive.Surface.Frame.Substitution.instantiate {number:=i} text k env "  ")).toList) : Single r.text := by
  have one : Single (Vive.Surface.Frame.Substitution.instantiate {number:=i} text k env "  ").text := by
    unfold Single
    simp only [String.toList,output]
    exact ordinary raw (by decide : Single "  ") valid
  rcases Parser.Family.Projection.spelling entry with rfl | ⟨cells,sub,rfl⟩
  · exact one
  · have kept : Written cells := fun _ m => words one _ (sub m)
    exact Single.append (by decide) (kept.join (by decide))

theorem file (h : Parser.Family.Projection.Expansion path lines pos previous fs books index stop ys)
    (rows : Written lines.toList) (input : OutputRows previous.toList) (known : Books books.codes) :
    OutputRows ys ∧ Books index.codes := by
  have scope : Books index.codes := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ok,_⟩ := h
    exact advance input known ok
  refine ⟨?_,scope⟩
  intro x m
  rcases row_origin h (binds scope) (by intro k v eq; simp at eq) m with hd|⟨_,_,rfl⟩|⟨_,_,s⟩|⟨j,hj,env,k,valid,old,entry,piece⟩
  · exact title rows hd
  · exact (by decide : Single "end")
  · exact schema rows s
  · rcases piece with rfl | ⟨src,ys,plan,y,hit,rfl⟩
    · exact leaf (rows _ (Array.mem_toList_iff.mpr (Array.getElem_mem hj))) valid entry
    · obtain ⟨r,mem,env,_,env_,_,entry⟩ := Parser.Family.Projection.origin plan (binds scope) (by intro k v eq; simp at eq) hit
      obtain ⟨i,live,rfl⟩ := Parser.Family.Projection.physical_member mem
      have text : Written (Parser.Family.Projection.physical src).toList := by
        simpa [Parser.Family.Projection.physical,Written,Single] using ((Text.splitOn_iff src '\n').mp rfl).clean
      change Single y.text
      exact leaf (text _ (Array.mem_toList_iff.mpr (Array.getElem_mem live))) env_ entry

end Projection

end Lines

end ViveProofs.Parser.Family
