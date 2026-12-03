-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lookup.Builder
import ViveProofs.Parser.Family.Lookup.Field
import ViveProofs.CodeColumns.Index

/-! Characterize every accepted key vector, including sparse tags
    when the source names are used as the search keys. Selected
    columns supply one decoded byte sequence per source row. -/
namespace ViveProofs.Parser.Family
open Vive
open Vive.Surface.Frame.CodeLookup
open Vive.Core.Result (bind_ok)
open Grammar.Lexical (Name)
namespace Lookup
open Vive.Surface.Frame (CodeGroup)
open Vive.Surface.Frame.CodeColumns (vocabulary)
open Vive.Source (Declaration)
open CodeColumns (memberName)
open Codes (Entry Numbered)

def Members (d : Declaration) (es : List Entry) := Numbered (Codes.names (vocabulary d).body) es

def Present (d : Declaration) := ∀ row ∈ d.body.toList.drop 1, row.words ≠ []

theorem Members.names (m : Members d es) (layout : Layout d) (filled : Present d) :
    es.map Prod.fst = (d.body.toList.drop 1).map memberName := by
  obtain ⟨_,_,schema,_⟩ := layout
  exact CodeColumns.numbered_names schema m filled

private theorem Members.count (m : Members d es) (layout : Layout d) (filled : Present d) :
    es.length = d.body.size-1 := by
  simpa using congrArg List.length (m.names layout filled)

def utf8 (e : Entry) : Key := (e.1.toUTF8.data,e.2)

def Labels (d : Declaration) (field : Option String) (es : List Entry) (ks : List Key) :=
  match field with
  | none => ks = es.map utf8
  | some f => ∃ j, Layout d ∧ Codes.Lookup.ByteField d f j ∧
      Mapped j es (d.body.toList.drop 1) ks ∧ (ks.map Prod.fst).Nodup

def Plan (d : Declaration) (field : Option String) (ks : List Key) :=
  ∃ es, Members d es ∧ Labels d field es ks

private theorem names_iff (read : CodeGroup.read d.header (vocabulary d).body = .ok g) :
    keys d none = .ok labels ↔ Labels d none g.members.toList labels.toList := by
  rw [keys,read]
  simp only [bind,Except.bind,pure,Except.pure,Except.ok.injEq,Labels]
  rw [←Array.toList_map,Array.toList_inj,eq_comm]
  rfl

private theorem chosen (read : CodeGroup.read d.header (vocabulary d).body = .ok g)
    (selected : column d f = .ok j) (filled : Present d) :
    keys d (some f) = .ok labels ↔
      Mapped j g.members.toList (d.body.toList.drop 1) labels.toList ∧ (labels.toList.map Prod.fst).Nodup := by
  have same := Members.count (d:=d) (Codes.read_sound read).numbered (column_iff.mp selected).1 filled
  rw [←rowKeys_iff (f:=f) same,keys,read]
  simp only [bind,Except.bind,selected,Array.toList_inj]
  cases d.body.foldlM (Builder.add g f j) {} (start:=1) <;> simp [pure,Except.pure]

theorem labels_iff (read : CodeGroup.read d.header (vocabulary d).body = .ok g) (filled : Present d) :
    keys d field = .ok labels ↔ Labels d field g.members.toList labels.toList := by
  cases field with
  | none => exact names_iff read
  | some f =>
    constructor
    · intro ok
      have aux := ok
      rw [keys,read] at aux
      obtain ⟨j,select,_⟩ := bind_ok (show (column d f >>= _) = .ok labels from aux)
      obtain ⟨layout,index⟩ := column_iff.mp select
      exact ⟨j,layout,index,(chosen read select filled).mp ok⟩
    · rintro ⟨j,layout,index,rest⟩
      exact (chosen read (column_iff.mpr ⟨layout,index⟩) filled).mpr rest

theorem keys_iff (filled : Present d) : keys d field = .ok labels ↔ Plan d field labels.toList := by
  constructor
  · intro h
    obtain ⟨g,read,_⟩ := bind_ok h
    exact ⟨g.members.toList,(Codes.read_sound read).numbered,(labels_iff read filled).mp h⟩
  · rintro ⟨es,m,ks⟩
    obtain ⟨g,read,rfl⟩ := (Codes.read_iff (header:=d.header)).mpr m
    exact (labels_iff read filled).mpr ks

end Lookup

end ViveProofs.Parser.Family
