-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Actual
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Index
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Source

/-! The maintained storage-window grammar is exactly the packed
    physical projection read by the checker with a named base and
    two lexical indices. Resolution preserves both indices. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall
open Grammar.Rule (ref)
open Vive.Core.Check (OperandScope)

private theorem next (schema : Schema g) :
    Accepts g (.seq (ref "storage-index") r) ws ↔ ∃ s rest, ws = s :: rest ∧ Index s ∧ Accepts g r rest := by
  rw [sequence]
  simp only [index_iff schema]
  constructor
  · rintro ⟨_,xs,rfl,⟨s,rfl,h⟩,read⟩
    exact ⟨s,xs,rfl,h,read⟩
  · rintro ⟨s,xs,rfl,h,read⟩
    exact ⟨[s],xs,rfl,⟨s,rfl,h⟩,read⟩

namespace Window

def Form (w : Window) := Header.Name w.owner ∧ Index w.start ∧ Index w.count

theorem form_iff (schema : Schema g) : Accepts g (ref "storage-window") ws ↔ ∃ w, ws = w.parts ∧ Form w := by
  simp only [reference schema.window,windowForm,name_first,keyword,next schema,literal_iff]
  constructor
  · rintro ⟨o,_,rfl,owner,_,rfl,a,_,rfl,start,_,rfl,b,_,rfl,count,rfl⟩
    exact ⟨⟨o,a,b⟩,rfl,owner,start,count⟩
  · rintro ⟨⟨o,a,b⟩,rfl,owner,start,count⟩
    exact ⟨o,_,rfl,owner,_,rfl,a,_,rfl,start,_,rfl,b,_,rfl,count,rfl⟩

theorem Form.spelled (h : Form w) : Spelled (pack w.parts) w := by
  have owner : Index w.owner := .inl h.1
  exact ⟨rfl,owner.excludes (by simp),h.2.1.excludes (by simp),h.2.2.excludes (by simp),
    h.2.1.excludes (by simp),h.2.2.excludes (by simp)⟩

theorem syntax_iff (schema : Schema g) : Packed g (ref "storage-window") source ↔ ∃ w, parse source = some w ∧ Form w := by
  constructor
  · rintro ⟨ws,rule,rfl⟩
    obtain ⟨w,rfl,h⟩ := (form_iff schema).mp rule
    exact ⟨w,parse_iff.mpr h.spelled,h⟩
  · rintro ⟨w,h,valid⟩
    exact ⟨w.parts,(form_iff schema).mpr ⟨_,rfl,valid⟩,(parse_iff.mp h).1⟩

theorem Resolved.form (h : Resolved d w pos i v) (names : NamedSlots d) : Form w :=
  ⟨names.named h.1,(bound_iff.mp h.2.2.2.1).index names,(bound_iff.mp h.2.2.2.2).index names⟩

theorem checked_iff (schema : Schema g) (names : NamedSlots d) :
    (OperandScope.ofProc d).callActual word pos = .ok (i,some v) ↔ ∃ w, word = pack w.parts ∧
      Accepts g (ref "storage-window") w.parts ∧ Resolved d w pos i v := by
  rw [actual_iff]
  constructor
  · rintro ⟨w,spell,ok⟩
    exact ⟨w,spell.1,(form_iff schema).mpr ⟨_,rfl,ok.form names⟩,ok⟩
  · rintro ⟨w,rfl,_,ok⟩
    exact ⟨w,(ok.form names).spelled,ok⟩

theorem accepted (schema : Schema g) (names : NamedSlots d) (ok : (OperandScope.ofProc d).callActual word pos = .ok (i,some v)) :
    Accepts g (ref "storage-window") (argument word) := by
  obtain ⟨w,syntax_,r⟩ := actual_iff.mp ok
  rw [argument,parse_iff.mpr syntax_]
  exact (form_iff schema).mpr ⟨_,rfl,r.form names⟩

end Window

end ViveProofs.CoreSyntax.Ebnf.StorageCall
