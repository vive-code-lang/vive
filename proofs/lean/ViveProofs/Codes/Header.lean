-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result.Lists
import ViveProofs.Text.Scan
import ViveProofs.Codes.Rows

namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Core.Result (bind_ok)

/-- A C macro has a nonempty suffix in the public namespace. -/
def Macro (s : String) : Prop :=
  s.startsWith "VIVE_CODES_" ∧ 11 < s.length ∧ Grammar.Lexical.Name s ∧ ¬['_','_'] <:+: s.toList

def Options (xs : List String) : Prop := xs = [] ∨ ∃ symbol, xs = ["c", symbol] ∧ Macro symbol

def Header (name : String) (options : List String) : Prop := Grammar.Lexical.Name name true ∧ Options options

theorem header_iff : Codes.checkHeader line name options = .ok () ↔ Header name options := by
  unfold Header
  rw [← Grammar.Lexical.name_iff name true]
  by_cases valid : Vive.Identifier.valid name true
  · simp only [Codes.checkHeader,valid,↓reduceIte,pure_bind,true_and]
    split
    · simp [Options,pure,Except.pure]
    · simp [Options,Macro,← Text.hasPair_iff,← Grammar.Lexical.name_iff,invalidCodeRow,Vive.Surface.failAt,and_assoc, pure, Except.pure]
    · rename_i nonempty invalid
      simp only [Options, invalidCodeRow,Vive.Surface.failAt]
      constructor
      · intro bad; contradiction
      · rintro (empty | ⟨macroName,eq,_⟩)
        · contradiction
        · exact (invalid _ eq).elim
  · simp [Codes.checkHeader,valid,invalidCodeRow,Vive.Surface.failAt,bind,Except.bind]

/-- The header after optional lookup generation. -/
def Declared (name : String) (options : List String) (xs : List String) (entries : List Entry) : Prop :=
  Header (Vive.SourceSlots.spelling name) options ∧ Numbered xs entries

theorem declared {d : Vive.Source.Declaration} (head : d.header.words = "codes" :: name :: opts)
    (ok : Codes.declare prior d = .ok (out,g)) :
    Header (Vive.SourceSlots.spelling name) opts ∧ Group g (names d.body) ∧ out = {prior with direct := prior.direct.insert name g} := by
  simp only [Codes.declare,head] at ok
  obtain ⟨_,header,rest⟩ := bind_ok ok
  obtain ⟨_,read,done⟩ := bind_ok rest
  cases done
  exact ⟨header_iff.mp header,read_sound read,rfl⟩

theorem declare_iff {d : Vive.Source.Declaration} (head : d.header.words = "codes" :: name :: opts) :
    (∃ out g, Codes.declare prior d = .ok (out,g) ∧ g.members.toList = entries) ↔
    Declared name opts (names d.body) entries := by
  constructor
  · rintro ⟨_,_,pass,rfl⟩
    obtain ⟨header,group,_⟩ := declared head pass
    exact ⟨header,group.numbered⟩
  · rintro ⟨header,numbering⟩
    obtain ⟨g,pass,eq⟩ := (read_iff (d := d)).mpr numbering
    refine ⟨{prior with direct := prior.direct.insert name g},g,?_,eq⟩
    simp [Codes.declare,head,header_iff.mpr header,pass,bind,Except.bind,pure,Except.pure]

theorem added {d : Vive.Source.Declaration} (head : d.header.words = "codes" :: name :: opts)
    (ok : Codes.add prior d = .ok out) :
    Header (Vive.SourceSlots.spelling name) opts ∧ ∃ g, Group g (names d.body) ∧ out = {prior with direct := prior.direct.insert name g} := by
  simp only [Codes.add,head,List.head?_cons,beq_self_eq_true,↓reduceIte] at ok
  obtain ⟨⟨_,_⟩,pass,done⟩ := bind_ok ok
  cases done
  obtain ⟨header,group,eq⟩ := declared head pass
  exact ⟨header,_,group,eq⟩

theorem add_iff {d : Vive.Source.Declaration} (head : d.header.words = "codes" :: name :: opts) :
    (Codes.add prior d).isOk ↔ ∃ entries, Declared name opts (names d.body) entries := by
  constructor
  · intro ok
    cases result : Codes.add prior d with
    | error e => rw [result] at ok; contradiction
    | ok out =>
      obtain ⟨header,_,group,_⟩ := added head result
      exact ⟨_,header,group.numbered⟩
  · rintro ⟨_,entries⟩
    obtain ⟨_,_,pass,_⟩ := (declare_iff (prior := prior) head).mpr entries
    simp [Codes.add,head,pass,bind,Except.bind,pure,Except.pure]
    rfl

open Vive.Core in
/-- In an imported table, only cells marked as byte literals can contain `::`. -/
theorem imported_table {d : Vive.Source.Declaration} (head : d.words = ["static","table",name])
    (ok : CodeColumns.addHeader prior d = .ok out) (row : Vive.Source.Line) (hr : row ∈ d.body) :
    ∀ cell ∈ row.words, ¬ByteLiterals.quoted cell → ¬ByteLiterals.packed cell →
      ¬[':',':'] <:+: cell.toList := by
  have no : (d.header.words.head? == some "codes") = false := by
    unfold Vive.Source.Declaration.words at head
    split at head <;> simp_all
  have plain : CodeColumns.schema? d = none := by simp [CodeColumns.schema?,no,guard]
  simp [CodeColumns.addHeader,plain,Codes.add,no,head] at ok
  obtain ⟨_,checked,_⟩ := bind_ok ok
  have body := (List.forM_toArray' d.body.toList checkNamedRow rfl).symm.trans checked
  have pass := Result.forM_ok body (Array.mem_toList_iff.mpr hr)
  unfold checkNamedRow at pass
  obtain ⟨_,passed,_⟩ := bind_ok pass
  refine Result.each passed ?_
  intro x prev ack success
  split at success
  · simp [invalidCodeRow,Vive.Surface.failAt,bind,Except.bind] at success
  · rename_i clean
    cases success
    exact ⟨⟨_,rfl⟩, by simpa [← Text.hasPair_iff] using clean⟩

def group? (codes : Codes) (family : String) :=
  codes.direct[family]? <|> match codes.rendered[family]? with
    | none => codes.indirect.bind (· family)
    | some d => d.get.1
def lookup (codes : Codes) (family member : String) := (group? codes family).bind (·.byName[member]?)

theorem family {d : Vive.Source.Declaration} (head : d.header.words = "codes" :: f :: opts)
    (ok : Codes.add prior d = .ok out) :
    ∃ g, group? out f = some g ∧ Group g (names d.body) := by
  obtain ⟨_,g,model,rfl⟩ := added head ok
  exact ⟨g,by simp [group?],model⟩

theorem Numbered.unique (a : Numbered toks xs) (b : Numbered toks ys) : xs = ys := by
  obtain ⟨_,_,first⟩ := a
  obtain ⟨_,_,second⟩ := b
  exact (first.unique second).1

def Has (tokens : List String) (key : String) (val : Nat) : Prop :=
  ∃ xs, Numbered tokens xs ∧ (key,val) ∈ xs

theorem tag {d : Vive.Source.Declaration} (head : d.header.words = "codes" :: f :: opts)
    (ok : Codes.add prior d = .ok out) (key : String) (val : Nat) :
    lookup out f key = some val ↔ Has (names d.body) key val := by
  obtain ⟨g,scope,model⟩ := family head ok
  simp only [lookup,scope,Option.bind,model.index.get]
  constructor
  · exact fun hit => ⟨_,model.numbered,hit⟩
  · rintro ⟨_,numbered,hit⟩
    rw [model.numbered.unique numbered]
    exact hit

theorem compatibility {d d' : Vive.Source.Declaration}
    (head : d.header.words = "codes" :: f :: opts) (head' : d'.header.words = "codes" :: f :: opts')
    (old : Codes.add pre d = .ok a) (new : Codes.add pre' d' = .ok b)
    (longer : names d'.body = names d.body ++ more) {k : String}
    (hit : lookup a f k = some n) : lookup b f k = some n := by
  obtain ⟨xs,⟨_,_,first⟩,mem⟩ := (tag head old ..).mp hit
  obtain ⟨_,_,group⟩ := family head' new
  apply (tag head' new ..).mpr
  refine ⟨_,group.numbered,?_⟩
  obtain ⟨_,_,used⟩ := group.numbered
  rw [longer] at used
  obtain ⟨_,eq,_⟩ := first.compatible used
  rw [eq]
  exact List.mem_append_left _ mem

end ViveProofs.Codes
