-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Actual
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Index
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Source
import ViveProofs.Text.Join

/-! The maintained storage-window grammar is exactly the packed
    physical projection with a whole or projected place and
    two lexical indices. Resolution preserves both indices. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall
open Grammar.Rule (ref)
open Vive.Core.Check (OperandScope)

namespace Window

def Form (w : Window) := CoreSyntax.StorageOp.Place w.owner ∧ Index w.start ∧ Index w.count

theorem form_iff (schema : Schema g) : Accepts g (ref "storage-window") ws ↔ ∃ w, ws = w.parts ∧ Form w := by
  have base := Ebnf.StorageOp.Single.place schema.place
  have index : Ebnf.StorageOp.Single g (ref "storage-index") Index := fun _ => index_iff schema
  simp only [reference schema.window,windowForm,base.first,keyword,index.first,literal_iff]
  constructor
  · rintro ⟨o,_,rfl,owner,_,rfl,a,_,rfl,start,_,rfl,b,_,rfl,count,rfl⟩
    exact ⟨⟨o,a,b⟩,rfl,owner,start,count⟩
  · rintro ⟨⟨o,a,b⟩,rfl,owner,start,count⟩
    exact ⟨o,_,rfl,owner,_,rfl,a,_,rfl,start,_,rfl,b,_,rfl,count,rfl⟩

private theorem owner_excludes (h : CoreSyntax.StorageOp.Place word) : '[' ∉ word.toList := by
  have name (n) (ok : CoreSyntax.StorageOp.OperandName n) : '[' ∉ n.toList :=
    Index.excludes (.inl ok) (by simp)
  rcases h with owner|path
  · exact name word owner
  apply ((Text.splitOn_iff word '.').mp rfl).excludes (by decide)
  change ∀ n ∈ word.splitOn ".", '[' ∉ n.toList
  unfold CoreSyntax.StorageOp.Path CoreSyntax.StorageOp.Parts at path
  cases e : word.splitOn "." with
  | nil => simp
  | cons base fields =>
    rw [e] at path
    exact List.forall_mem_cons.mpr ⟨name base path.2.1,fun n m => name n (.inl (path.2.2 n m))⟩

theorem Form.spelled (h : Form w) : Spelled (pack w.parts) w := by
  exact ⟨rfl,owner_excludes h.1,h.2.1.excludes (by simp),h.2.2.excludes (by simp),
    h.2.1.excludes (by simp),h.2.2.excludes (by simp)⟩

theorem syntax_iff (schema : Schema g) : Packed g (ref "storage-window") source ↔ ∃ w, parse source = some w ∧ Form w := by
  constructor
  · rintro ⟨ws,rule,rfl⟩
    obtain ⟨w,rfl,h⟩ := (form_iff schema).mp rule
    exact ⟨w,parse_iff.mpr h.spelled,h⟩
  · rintro ⟨w,h,valid⟩
    exact ⟨w.parts,(form_iff schema).mpr ⟨_,rfl,valid⟩,(parse_iff.mp h).1⟩

theorem Resolved.form (h : Resolved d w pos i v) (names : NamedSlots d) : Form w :=
  ⟨.inl (names.named h.1),h.2.2.2.1.index names,h.2.2.2.2.index names⟩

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
