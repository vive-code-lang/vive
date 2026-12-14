-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Site
import ViveProofs.CoreSyntax.File.Frame

/-! Every retained procedure or frame row identifies its exact original line
    in the source file. The header and all body instructions have
    source byte intervals and one-based physical line numbers. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source
open Rows (Row)

theorem Authored.written (a : Authored text r) : lineTokens r.slice = File.written r :=
  (a.words _).mpr ((Unicode.tokens_iff _).mp rfl)

theorem Document.position (doc : Document text rows last) (split : rows = pre ++ r :: post) :
    r.number = pre.length+1 ∧ Authored text r := by
  apply doc.index
  rw [split]
  simp

theorem Interval.source_header (i : Interval file r body d) (pos : Authored text r) :
    ∃ src p, Text.Suffix text r.slice.startPos.byteIdx src ∧ d.procedure = some p ∧ Header.SourceHeader src p d.isPrivate := by
  obtain ⟨p,found,sig⟩ := i.declared
  obtain ⟨tail,at_⟩ := pos.spelling
  have span := pos.boundary
  have last := (lineEnd_iff (Nat.le_trans span.ordered span.valid)).mpr span
  have read : lineTokens ⟨text,r.slice.startPos,⟨lineEnd text r.slice.startPos.byteIdx⟩⟩ = written r := by
    rw [last,←pos.source]
    exact pos.written
  obtain ⟨_,_,first,lex⟩ := (Unicode.lineWords_iff at_).mp read
  refine ⟨_,p,at_,found,_,_,_,first,lex,sig,?_⟩
  rw [Declaration.isPrivate,i.opening]; rfl

private theorem body_line {d : Declaration} (instr : d.body.toList = retained file body) :
    ln ∈ d.body.toList ↔ ∃ x ∈ body, written x ≠ [] ∧ ln = lineAt file x := by
  rw [instr,retained,List.mem_filterMap]
  constructor
  · rintro ⟨x,mem,ok⟩
    split at ok
    · contradiction
    · exact ⟨x,mem,by assumption,(Option.some.inj ok).symm⟩
  · rintro ⟨x,mem,full,rfl⟩
    exact ⟨x,mem,if_neg full⟩

theorem Interval.line_iff (i : Interval file r body d) :
    ln ∈ d.body.toList ↔ ∃ x ∈ body, written x ≠ [] ∧ ln = lineAt file x := body_line i.instructions

/-- The physical ordinal is an index into this document's row stream.
    It locates the exact tokens and source interval. -/
def At (text : String) (file : Option String) (rows : List Row) (line : Line) :=
  ∃ r, rows[line.number - 1]? = some r ∧ Authored text r ∧ line = lineAt file r

private theorem at_loc (doc : Document text rows stop) (split : rows = pre ++ r :: post) :
    At text file rows (lineAt file r) := by
  obtain ⟨n,a⟩ := doc.position split
  refine ⟨r,?_,a,rfl⟩
  change rows[r.number-1]? = some r
  rw [n,split]; simp

def HeaderAt (text : String) (file : Option String) (rows : List Row) (line : Line) :=
  ∃ r, rows[line.number - 1]? = some r ∧ Authored text r ∧ line = headerAt file r

def Positions (text : String) (file : Option String) (rows : List Row) (d : Declaration) :=
  HeaderAt text file rows d.header ∧
      ∃ end_ : Row, rows[end_.number - 1]? = some end_ ∧ written end_ = ["end"] ∧
        ∀ ln ∈ d.body.toList, At text file rows ln ∧ d.header.number < ln.number ∧ ln.number < end_.number

private theorem index_of (doc : Document text rows stop) (split : rows = pre ++ r :: tail) :
    rows[r.number-1]? = some r := by
  rw [(doc.position split).1,split]
  simp

/-- The same positions apply whether a block has an explicit marker
    after its rows or ends on its last row. -/
private theorem span_positions {d : Declaration} (doc : Document text rows stop) (split : rows = pre ++ head :: (body ++ tail))
    (opening : d.header = headerAt file head) (lines : d.body.toList = retained file body) :
    HeaderAt text file rows d.header ∧
      ∀ ln ∈ d.body.toList, At text file rows ln ∧ d.header.number < ln.number ∧ ln.number ≤ pre.length+1+body.length := by
  have start := (doc.position split).1
  constructor
  · rw [opening]
    exact ⟨head,index_of doc split,(doc.position split).2,rfl⟩
  intro ln mem
  obtain ⟨x,m,_,rfl⟩ := (body_line lines).mp mem
  obtain ⟨before,after,eq⟩ := List.append_of_mem m
  have sight : rows = (pre ++ head :: before) ++ x :: (after ++ tail) := by simp [split,eq]
  refine ⟨at_loc doc sight,?_⟩
  rw [opening]
  change head.number < x.number ∧ x.number ≤ _
  rw [start,(doc.position sight).1,eq]
  simp only [List.length_append,List.length_cons]
  omega

theorem Site.positions (site : Site file rows d) (doc : Document text rows stop) : Positions text file rows d := by
  obtain ⟨pre,head,body,last,rest,split,span,close⟩ := site
  have marker : rows = (pre ++ head :: body) ++ last :: rest := by simp [split]
  obtain ⟨header,places⟩ := span_positions doc split span.opening span.instructions
  refine ⟨header,last,index_of doc marker,close,?_⟩
  intro ln mem
  obtain ⟨at_,lo,hi⟩ := places ln mem
  refine ⟨at_,lo,?_⟩
  rw [(doc.position marker).1,List.length_append,List.length_cons]
  omega

/-- Reconstruct the exact lexical header, including publication. -/
def authoredLayout (d : Declaration) : Line :=
  if d.exported then {d.header with content := .text ("pub" :: d.header.words)} else d.header

private theorem roundtrip (line : Line) (plain : line.content = .text line.words) :
    authoredLayout (File.layout line) = line := by
  rcases layout_shape line with eq | ⟨name,fs,words,eq⟩
  · rw [eq];rfl
  rw [eq]
  change {line with content := .text ("pub"::"frame"::name::fs)} = line
  rw [←words,←plain]

private theorem number (line : Line) : (File.layout line).header.number = line.number := by
  rcases layout_shape line with eq | ⟨_,_,_,eq⟩ <;> rw [eq] <;> rfl

theorem FrameSite.positions (site : FrameSite file rows d) (doc : Document text rows stop) :
    HeaderAt text file rows (authoredLayout d) ∧
      ∃ last : Row, rows[last.number-1]? = some last ∧ (rows[last.number]?.all fun x => Rows.topLevel x.slice) ∧
        ∀ ln ∈ d.body.toList, At text file rows ln ∧ d.header.number < ln.number ∧ ln.number ≤ last.number := by
  obtain ⟨pre,head,body,last,rest,split,_,⟨lead,eq,_⟩,close,rfl⟩ := site
  have ending : rows = (pre ++ lead) ++ last :: rest := by
    rw [split,←List.cons_append,eq]
    simp
  obtain ⟨header,places⟩ := span_positions (d := addRows (File.header (headerAt file head)) file body) doc split rfl rfl
  have raw : authoredLayout (addRows (File.layout (headerAt file head)) file body) = headerAt file head :=
    roundtrip _ rfl
  rw [raw]
  refine ⟨header,last,index_of doc ending,?_,?_⟩
  · rw [doc.frameEnd ending] at close
    rw [(doc.position ending).1,ending]
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    simpa [List.head?_eq_getElem?] using close
  intro ln mem
  obtain ⟨at_,lo,hi⟩ := places ln mem
  have len := congrArg List.length eq
  simp only [List.length_cons,List.length_append,List.length_nil] at len
  refine ⟨at_,?_,?_⟩
  · change (File.layout (headerAt file head)).header.number < ln.number
    rw [number]
    exact lo
  rw [(doc.position ending).1,List.length_append]
  omega

theorem FrameSite.published_words (site : FrameSite file rows d) (pub : d.exported) :
    d.header.words = d.words := by
  obtain ⟨_,head,_,_,_,_,_,_,_,rfl⟩ := site
  rcases layout_shape (headerAt file head) with bare|⟨name,fs,_,eq⟩
  · rw [bare] at pub
    cases pub
  · rw [eq];rfl

end ViveProofs.CoreSyntax.File
