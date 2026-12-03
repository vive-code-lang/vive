-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module
import ViveProofs.CoreSyntax.File.Bodies
import ViveProofs.CoreSyntax.File.Location

/-! The physical file path in the public Core reader. The source
    selects this path when the declaration pass needs no logical
    headers or mixed-language directives. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source
open Rows (Row)
open Header (bind_iff)

/-- Check for directives both at top level and inside a procedure. -/
def physical (slice : Substring) :=
  (Bodies.directive {} ⟨0,slice⟩ none).isNone && !(slice.trimLeft.dropPrefix? "surface ".toSubstring).isSome

def direct (source : String) := !needsFrameImports source && !Rows.any source (!physical ·)

private theorem directive (r : Row) (ok : physical r.slice) (cur : Option Declaration) :
    Bodies.directive {} r cur = none := by
  simp only [physical,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none] at ok
  obtain ⟨normal,body⟩ := ok
  cases cur with
  | none => simpa [Bodies.directive] using normal
  | some d => simp [Bodies.directive,body]; rfl

private theorem locals (h : direct source) (doc : Document source rows stop) :
    Plain (bodyContext file imports {} false) rows := by
  have no : Rows.any source (!physical ·) = false := by simpa using (Bool.and_eq_true_iff.mp h).2
  intro r mem cur
  apply directive
  cases e : physical r.slice
  · have bad : Rows.any source (!physical ·) := doc.any_iff.mpr ⟨_,mem,by simp [e]⟩
    rw [no] at bad
    contradiction
  · rfl

theorem parseCore_iff (h : direct text) (input : Document text rows stop) :
    parseCore text file imports = .ok m ↔
      ∃ b, Read (Block (bodyContext file imports {} false)) rows (initial file imports.shapes) b ∧
        b.current = none ∧ b.result = m := by
  have absent : needsFrameImports text = false := by simpa using (Bool.and_eq_true_iff.mp h).1
  let ctx := bodyContext file imports {} false
  have local_ := locals (file := file) (imports := imports) h input
  have plain : parseCore text file imports = Prod.fst <$> ctx.read text imports.shapes := by
    simp only [parseCore,absent,Bool.false_eq_true,if_false,pure_bind,coreBodies,ctx]
  rw [plain]
  change (do let pair ← ctx.read text imports.shapes; return pair.1) = .ok m ↔ _
  rw [bind_iff]
  constructor
  · rintro ⟨⟨_,_⟩,done,eq⟩
    cases eq
    obtain ⟨b,read,closed,result,_⟩ := (read_iff input local_).mp done
    exact ⟨b,read,closed,result⟩
  · rintro ⟨b,rows_,closed,result⟩
    refine ⟨(m,{}),(read_iff input local_).mpr ?_,rfl⟩
    exact ⟨b,rows_,closed,result,rfl⟩

theorem empty_names (file : Option String) : (bodyContext file {} {} false).calls.nominals = {} := by rfl

end ViveProofs.CoreSyntax.File
