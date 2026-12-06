-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Embedded.Entries

/-! Follow an indexed retained frame back through the mixed file
    traversal to its emitting transition and original physical row. -/
namespace ViveProofs.CoreSyntax.Embedded
open Vive.Source.Rows (Row all)
open Vive.Source.Bodies (Context State)
open File (Walk Event Grouped)

/-- A prefix of the forward walk ending at the transition which
    records this particular frame at inventory slot `index`. -/
inductive Recorded (text : String) (ctx : Context) (rows : List Row) (index : Nat) (item : Item) :
    Nat → State → Prop where
  | write (row : rows[i]? = some r) (event : Event text ctx r s t skip) (recorded : Written text ctx r s index item) :
      Recorded text ctx rows index item i s
  | earlier (row : rows[i]? = some r) (event : Event text ctx r s t skip)
      (next : Recorded text ctx rows index item (i+1+skip.lines) t) : Recorded text ctx rows index item i s

theorem trace (walk : Walk rows (Event text ctx) i s t) (keep : ctx.retain = true)
    (at_ : t.embedded.frames[k]? = some item) :
    s.embedded.frames[k]? = some item ∨ Recorded text ctx rows k item i s := by
  induction walk with
  | eof _ => exact .inl at_
  | next row event _ more =>
    rcases more at_ with existed | later
    · rcases step_origin event keep item existed with before | atRow
      · exact .inl before
      · exact .inr (.write row event atRow)
    · exact .inr (.earlier row event later)

theorem recorded (run : Grouped text ctx shapes module saved) (keep : ctx.retain = true)
    (at_ : saved.frames[k]? = some item) :
    Recorded text ctx (all text).toList k item 0 {blocks := File.initial ctx.file shapes} := by
  obtain ⟨rows,stop,out,rows_,walk,final_⟩ := run
  rw [File.all_iff.mpr ⟨stop,rows_⟩]
  simp only [File.Finish,keep,if_true] at final_
  rw [←final_.2.2] at at_
  rcases trace walk keep at_ with impossible | found
  · simp at impossible
  · exact found

theorem Recorded.atRow (rec_ : Recorded text ctx rows k item i start) :
    ∃ j r s t skip, i ≤ j ∧ rows[j]? = some r ∧ Event text ctx r s t skip ∧ Written text ctx r s k item := by
  induction rec_ with
  | write row event add => exact ⟨_,_,_,_,_,Nat.le_refl _,row,event,add⟩
  | earlier _ _ _ ih =>
    obtain ⟨j,r,s,t,skip,le,found⟩ := ih
    exact ⟨j,r,s,t,skip,by omega,found⟩

/-- The selected block begins at this indexed physical directive and
    yields its exact token sequence under the mixed scalar scanner. -/
def Physical (text path : String) (sites : Array Vive.Surface.Frame.RowOrigin) (ts : Array Vive.Surface.Token) :=
  ∃ i r, (all text)[i]? = some r ∧ r.number = i+1 ∧
    ∃ raw, Block text path r raw ∧ ts = Vive.Surface.Frame.Logical.privateTokens sites raw

theorem Recorded.physical (rec_ : Recorded text ctx (all text).toList k item i start) :
    Physical text ctx.path ctx.sites item.2.1 := by
  obtain ⟨j,r,_,_,_,_,hit,_,written⟩ := rec_.atRow
  rw [Array.getElem?_toList] at hit
  exact ⟨j,r,hit,(File.lookup hit).1,written.tokens⟩

theorem frame (run : File.Mixed text file imports prepared true module saved)
    (item : Item) (member : item ∈ saved.frames.toList) :
    Physical text (file.getD "<source>") (Vive.Source.bodyContext file imports prepared true).sites item.2.1 := by
  obtain ⟨i,key⟩ := List.getElem?_of_mem member
  rw [Array.getElem?_toList] at key
  exact (recorded run.2 rfl key).physical

end ViveProofs.CoreSyntax.Embedded
