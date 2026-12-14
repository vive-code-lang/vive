-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Partition
import ViveProofs.CoreSyntax.File.Continuation
import ViveProofs.CoreSyntax.File.Walk
import ViveProofs.CoreSyntax.File.Reader

/-! Each continued Core header or instruction derives from a single
    lexical interval of the original physical partition. -/
namespace ViveProofs.CoreSyntax.Composition
open Vive.Source.Rows (Row Extent Cursor nesting)
open Header (bind_iff)

def Collected (text : String) (row : Row) (before after : Array String) (skip : Extent) :=
  if nesting row.slice 0 = 0 then after = before.push row.slice.toString ∧ skip = {}
  else ∃ view stop, File.Continued text row view stop ∧ after = before.push view.slice.toString ∧
    skip = row.after.extent stop

private theorem agreement (text : String) : File.Agreement text collectRow (Collected text) := by
  constructor
  · intro row pos _ a b k
    unfold collectRow Collected Vive.Source.Rows.grouped
    simp only [beq_iff_eq]
    split
    · simp [bind,Except.bind,pure,Except.pure,Cursor.extent,eq_comm]
    · simp only [bind_iff,Prod.exists,File.continued_iff pos,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
      simp only [eq_comm]
  · intro row pos src a b k read
    unfold Collected at read
    split at read
    · rw [read.2,File.no_advance]; exact src
    · obtain ⟨_,_,spans,_,rfl⟩ := read
      exact spans.resume pos src

def Part.Grouped (p q : Part) :=
  if p.source.any (fun s => nesting s.toSubstring 0 != 0) then
    ∃ rows stop, File.Document p.text rows stop ∧ File.Walk rows (Collected p.text) 0 #[] q.source.toArray
  else p = q

theorem Part.physical_iff (p q : Part) : p.physical? = some q ↔ p.Grouped q := by
  unfold Part.physical? Part.Grouped
  by_cases begins : p.source.any (fun s => nesting s.toSubstring 0 != 0)
  · simp only [begins,Bool.not_true,Bool.false_eq_true,↓reduceIte,pure_bind]
    let run := Vive.Source.Rows.foldM p.text collectRow {} #[]
    have read : run = .ok q.source.toArray ↔
        ∃ rows stop, File.Document p.text rows stop ∧ File.Walk rows (Collected p.text) 0 #[] q.source.toArray := by
      constructor
      · intro ok
        obtain ⟨rows,stop,doc⟩ := File.Document.exists p.text
        exact ⟨_,_,doc,(File.walk_iff doc (agreement _) .start).mp ok⟩
      · rintro ⟨_,_,doc,walk⟩
        exact (File.walk_iff doc (agreement _) .start).mpr walk
    rw [←read]
    change (run.toOption.bind fun lines => match lines.toList with
      | h::t => some {head := h,tail := t} | _ => none) = some q ↔ _
    cases run with
    | error _ => simp [Except.toOption]
    | ok lines =>
      simp only [Except.toOption,Option.bind_some,Except.ok.injEq,←Array.toList_inj,List.toList_toArray]
      cases q
      cases eq : lines.toList <;> simp [Part.source,eq]
  · simp [begins]

def Part.WithGroups (p : Part) (form : Part → Prop) :=
  ∃ q, p.Grouped q ∧ form q

def Part.withGroups (p : Part) (form : Part → Prop) (valid : DecidablePred form) :
    Decidable (p.WithGroups form) := by
  cases eq : p.physical? with
  | none => exact isFalse (by simp [Part.WithGroups,←Part.physical_iff,eq])
  | some q =>
    letI := valid q
    exact decidable_of_iff (form q) (by simp [Part.WithGroups,←Part.physical_iff,eq])

end ViveProofs.CoreSyntax.Composition
