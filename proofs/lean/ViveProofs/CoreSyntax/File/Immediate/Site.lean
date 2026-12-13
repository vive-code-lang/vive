-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Immediate.History
import ViveProofs.CoreSyntax.File.Position
import ViveProofs.CoreSyntax.File.Source

/-! An immediate declaration belongs to an indexed physical source
    row. Its words are the original lexical components before any
    nominal substitution and its stored coordinates remain exact. -/
namespace ViveProofs.CoreSyntax.File.Immediate
open Vive.Source (Declaration Line)
open Vive.Source.Rows (Row)
open Vive.Surface.Frame (TypeNames)

structure Location (line : Line) (d : Declaration) : Prop where
  file : d.header.file = line.file
  number : d.header.number = line.number
  column : d.header.column = line.column
  emptyBody : d.body = #[]

private theorem initial (env : TypeNames) (line : Line) : Location line (env.declaration (File.header line)) := by
  unfold TypeNames.declaration
  simp only [Id.run,File.header,pure_bind]
  repeat' first
    | solve | exact ⟨rfl,rfl,rfl,rfl⟩
    | split

theorem Published.location (pub : Published env line d) : Location line d := by
  cases pub with
  | raw => exact initial env line
  | indexed =>
    unfold TypeNames.declaration
    simp only [Id.run,annotated,span_eq,pure_bind]
    split <;> exact ⟨rfl,rfl,rfl,rfl⟩

structure Site (types : TypeNames) (text : String) (file : Option String) (rows : List Row)
    (d : Declaration) (row : Row) : Prop where
  index : rows[d.header.number-1]? = some row
  position : Authored text row
  produced : Published types (headerAt file row) d

theorem Origin.site (s : Origin env file rows d) (doc : Document text rows stop) :
    ∃ r, Site env text file rows d r := by
  obtain ⟨r,mem,pub⟩ := s
  obtain ⟨pre,post,eq⟩ := List.append_of_mem mem
  obtain ⟨n,auth⟩ := doc.position eq
  have same : d.header.number = pre.length + 1 := pub.location.number.trans n
  exact ⟨r,by rw [same,eq]; simp,auth,pub⟩

theorem Site.unique (a : Site types text file rows d r) (b : Site types text file rows d q) : r = q :=
  Option.some.inj (a.index.symm.trans b.index)

theorem Site.at_ (s : Site {} text file rows d r) : HeaderAt text file rows d.header :=
  ⟨r,s.index,s.position,s.produced.header⟩

theorem Site.words (s : Site {} text file rows d r) : Words none r d.header.words := by
  rw [s.produced.header]
  exact ⟨_,(Unicode.tokens_iff _).mp rfl,rfl⟩

theorem Site.external (s : Site env text file rows d r) (signed : External d) :
    ∃ p, Header.Declared (Vive.Source.visibleHeader (written r)) p ∧ d = env.declaration (annotated (headerAt file r) p) := by
  obtain ⟨p,_,ok,eq⟩ := s.produced.external signed
  exact ⟨p,ok,eq⟩

theorem site (physical : direct text) (cache : Original prepared) (doc : Document text rows stop)
    (read : Vive.Source.parseCore text file imports prepared = .ok m) (mem : d ∈ m.declarations.toList) (single : ¬Block d) :
    ∃ r, Site (scope file imports prepared).calls.nominals text file rows d r :=
  (origin physical cache doc read mem single).site doc

theorem authored (format : standalone text) (doc : Document text rows stop)
    (parse : Vive.Source.parse text file = .ok m) (mem : d ∈ m.declarations.toList) (single : ¬Block d) :
    ∃ r, Site {} text file rows d r := by
  have direct_ := (Bool.and_eq_true_iff.mp format).2
  have parsed := (source_iff direct_).mpr ((parse_iff format).mp parse)
  exact site direct_ Original.none doc parsed mem single

def Here (text : String) (file : Option String) (d : Declaration) (r : Row) :=
  ∃ rows stop, Document text rows stop ∧ Site {} text file rows d r

theorem Here.original (h : Here text file d r) :
    Authored text r ∧ d.header = headerAt file r ∧ Words none r d.header.words := by
  obtain ⟨_,_,_,site⟩ := h
  exact ⟨site.position,site.produced.header,site.words⟩

theorem Here.normalized (pos : Here text file d r) :
    d.header.words = Vive.Source.visibleHeader (written r) :=
  congrArg Line.words pos.original.2.1

theorem Here.spelled (pos : Here text file d r) (valid : d.header.words.take 2 ≠ ["private","private"]) :
    Vive.Source.sourceHeader d.header.words = written r := by
  rw [pos.normalized] at valid ⊢
  exact Header.source_header _ valid

theorem here (format : standalone text) (parse : Vive.Source.parse text file = .ok m)
    (mem : d ∈ m.declarations.toList) (single : ¬Block d) : ∃ r, Here text file d r := by
  obtain ⟨rows,stop,doc⟩ := Document.exists text
  obtain ⟨r,site⟩ := authored format doc parse mem single
  exact ⟨r,rows,stop,doc,site⟩

theorem External.single (e : External d) : ¬Block d := by
  rintro ⟨k,block,eq⟩
  obtain ⟨tag,ext,head⟩ := e
  cases Option.some.inj (eq.symm.trans head)
  simp at ext
  rcases ext with rfl | rfl <;> simp at block

theorem Here.signature (pos : Here text file d r) (external : External d) :
    ∃ p, d.procedure = some p ∧ Header.Declared (Vive.Source.visibleHeader (written r)) p := by
  obtain ⟨_,_,_,site⟩ := pos
  obtain ⟨sig,grammar,rfl⟩ := site.external external
  exact ⟨sig,rfl,grammar⟩

/-- A stable kind emitted directly as a header with no signature. -/
def StableTag (k : String) := Names.Stable k ∧ k ∉ ["method","foreign"]

theorem Published.stable (pub : Published env line d) (ok : StableTag k) (tag : d.words.head? = some k) :
    d = File.header line := by
  cases pub with
  | raw => exact Names.stable_kind env rfl ok.1 tag
  | @indexed p ext sig =>
    obtain ⟨key,member,head⟩ := ext
    have first : (annotated line p).words.head? = some key := head
    have keep := Names.kind (d := annotated line p) env rfl first (List.mem_cons_of_mem _ member)
    cases Option.some.inj (keep.symm.trans tag)
    exact (ok.2 member).elim

theorem Site.stable (site : Site types text file rows d r) (ok : StableTag k) (tag : d.words.head? = some k) :
    d = File.header (headerAt file r) :=
  site.produced.stable ok tag

end ViveProofs.CoreSyntax.File.Immediate
