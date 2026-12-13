-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Collection.Lookup

/-! A source file determines its masked physical lines and the
    complete collection walk over those lines. Its resulting table
    contains exactly the named entries of that walk. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (DeclarationFamilies DeclarationFamily declarationFamilies)
open Vive.Surface.Frame.Collection (State)
open Vive.Source.Comments (templateRows templateMask)
open CoreSyntax.Comments (Input Protected rows_iff template_mask)
open Total (Result)

namespace Collection

structure Document (path source : String) (lines : Array String) (entries : List Entry) (last : State) : Prop where
  input : Input source lines
  walk : Walk path lines (Protected source) {} entries last
  eof : last.pos = lines.size

def Collected (path source : String) (out : DeclarationFamilies) :=
  ∃ lines entries last, Document path source lines entries last ∧ last.families = out

theorem Document.run (h : Document path source lines entries last) : declarationFamilies path source = .ok last.families := by
  change Vive.Surface.Frame.Collection.run path (templateRows source) (templateMask (templateRows source)) {} = _
  have same := rows_iff.mpr h.input
  subst lines
  exact h.walk.read (Nat.le_of_eq h.eof.symm) (fun _ => template_mask)

theorem collected_iff : declarationFamilies path source = .ok fs ↔ Collected path source fs := by
  constructor
  · intro read
    have mask : Mask (templateMask (templateRows source)) (Protected source) := fun _ => template_mask
    have bound : ({} : State).pos ≤ (templateRows source).size := Nat.zero_le _
    obtain ⟨es,last,h,stop,eq⟩ := (run_iff mask bound).mp read
    exact ⟨_,es,last,⟨rows_iff.mp rfl,h,stop⟩,eq⟩
  · rintro ⟨_,_,_,doc,rfl⟩; exact doc.run

theorem outcomes (path source) :
    (∃ fs, Collected path source fs) ∨
    (∃ msg, declarationFamilies path source = .error msg ∧ Total.Diagnostic path msg) := by
  have ok : Result path (declarationFamilies path source) := checked {}
  cases read : declarationFamilies path source with
  | ok fs => exact .inl ⟨fs,collected_iff.mp read⟩
  | error e => exact .inr ⟨e,rfl,ok.failure read⟩

theorem Document.lookup (h : Document path source lines entries state) :
    state.families[key]? = some d ↔ Has path entries key d := by simpa using h.walk.lookup (n:=key) (d:=d)

theorem Document.properties (h : Document path source lines es state) :
    state.families.size = es.length ∧ Unique es ∧ Ordered es :=
  ⟨by simpa using h.walk.count,h.walk.unique,h.walk.ordered⟩

def Origin (path src key : String) (d : DeclarationFamily) := ∃ lines es s, Document path src lines es s ∧ Has path es key d

theorem lookup_iff (read : declarationFamilies path source = .ok fs) : fs[n]? = some d ↔ Origin path source n d := by
  obtain ⟨lines,es,s,doc,rfl⟩ := collected_iff.mp read
  constructor
  · intro hit; exact ⟨_,_,_,doc,doc.lookup.mp hit⟩
  · rintro ⟨_,_,_,doc',mem⟩
    rw [Except.ok.inj (doc.run.symm.trans doc'.run)]
    exact doc'.lookup.mpr mem

end Collection

end ViveProofs.Parser.Family
