-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.CHeader.Keys
import ViveProofs.Codes.CHeader.Spelling
import ViveProofs.Codes.Lookup

namespace ViveProofs.Codes.CHeader

open Vive.Source (Files)

/-- Pair each member of a code family with its complete invocation in
    the emitted C macro. Host preprocessing and C evaluation receive
    the displayed tokens, including any math-header macros. -/
structure Certificate (files : Files) (path symbol header : String) where
  source : Source files path symbol
  expected : Expected source.codes source.doc
  written : Written header symbol expected.rows

def certify (files : Files) (path symbol header : String) : Except String (Certificate files path symbol header) := do
  let src ← source? files path symbol
  let value ← expected? src.codes src.doc
  let some spelling := written? header symbol value.rows | throw s!"macro '{symbol}' differs from its lexical code family"
  return ⟨src,value,spelling⟩

variable (c : Certificate files path symbol header)

/-- All callbacks in the reported block follow the source numbering,
    including explicit sparse assignments and subsequent implicit values. -/
theorem Certificate.order : Numbered (tokens c.source.doc) (c.expected.rows.map Row.entry) :=
  c.expected.order

theorem Certificate.atRow {i : Nat} (entry : c.expected.group.members[i]? = some member) :
    ∃ r line, c.expected.rows[i]? = some r ∧ FromRow c.source.codes c.source.doc c.expected.layout i member r ∧
      (header.splitOn "\n")[c.written.index+1+i]? = some line ∧
      Invocation c.written.param r line (c.expected.rows.drop (i+1)) := by
  obtain ⟨r,slot,meaning⟩ := c.expected.values.entryAt (j := i) (by simpa using entry)
  obtain ⟨line,here,call⟩ := c.written.atRow slot
  exact ⟨r,line,slot,by simpa using meaning,here,call⟩

/-- The exact line at zero-based position i in the callback sequence. -/
def Certificate.displays (i : Nat) (args : List (List Char)) :=
  (header.splitOn "\n")[c.written.index+1+i]? =
    some (String.mk (intro c.written.param ++ parameters args ++ trailer (c.expected.rows.drop (i+1))))

theorem Certificate.arguments {i : Nat} (entry : c.expected.group.members[i]? = some member) :
    ∃ r ts, FromRow c.source.codes c.source.doc c.expected.layout i member r ∧
      c.displays i ts ∧ Spelled r.arguments ts := by
  obtain ⟨r,line,_,row,pos,inv⟩ := c.atRow entry
  obtain ⟨ts,shape,spell⟩ := inv.tokens
  exact ⟨r,ts,row,by rw [displays,pos,←shape];rfl,spell⟩

/-- At any position in a declared schema, read the physical source
    cell and the corresponding C argument in the same rendered row. -/
theorem Certificate.cell {i j : Nat} (schema : c.expected.layout = some cols)
    (member : c.expected.group.members[i]? = some m) (field : cols[j]? = some col) :
    ∃ line raw ts spelling arg,
      c.source.doc.body[i+1]? = some line ∧ line.words[j+1]? = some raw ∧
      c.displays i ts ∧ ts[j+2]? = some spelling ∧ Attribute c.source.codes col raw arg ∧ Spelling arg spelling := by
  obtain ⟨r,ts,⟨_,row⟩,line,spell⟩ := c.arguments member
  rw [schema] at row
  obtain ⟨src,pos,_,_,attrs⟩ := row
  obtain ⟨text,arg,raw,idx,val⟩ := attrs.get (j := j) (by simpa using field)
  have at_ : r.arguments[j+2]? = some arg := idx
  obtain ⟨token,found,ok⟩ := spell.get at_
  exact ⟨src,text,ts,token,arg,pos,by simpa using raw,line,found,val,ok⟩

theorem Certificate.has_iff {name : String} {tag : Nat} :
    Has (tokens c.source.doc) name tag ↔ ∃ r ∈ c.expected.rows, r.name = name ∧ r.tag = tag := by
  rw [←c.expected.member_iff,List.mem_map]
  simp [Row.entry]

/-- For a lookup and macro rooted in the same authored declaration,
    the generated search returns precisely the tag of a matching C row. -/
theorem Certificate.search (l : Lookup.Certificate files root) (doc : l.source.doc = c.source.doc)
    (a : Lookup.Input) (value : UInt64) :
    Lookup.Returns l.selected.graph l.proc a (some value) ↔
      ∃ row ∈ c.expected.rows, row.tag = value.toNat ∧ l.source.keys row.name row.tag = some a.data := by
  have same : l.source.tokens = tokens c.source.doc := congrArg tokens doc
  rw [l.hit_iff,same]
  constructor
  · rintro ⟨name,key,member⟩
    obtain ⟨row,inside,rfl,id⟩ := c.has_iff.mp member
    exact ⟨row,inside,id,by rw [id]; exact key⟩
  · rintro ⟨row,inside,id,key⟩
    exact ⟨row.name,by rw [←id]; exact key,c.has_iff.mpr ⟨row,inside,rfl,id⟩⟩

/-- Two readers at the same physical family in one snapshot have the
    same unexpanded source rows, including the spelling of each cell. -/
theorem Source.same {q : Vive.Core.CheckedProc} (src : Source files q.decl.origin symbol)
    (op : Lookup.Origin files q) (site : op.index = src.kept.header.number-1) : op.doc = src.doc := by
  simp only [Source.doc,declaration,Lookup.Origin.doc,site,Option.some.inj (op.original.symm.trans src.snapshot)]

/-- A macro and the selected search procedure for one physical family. -/
structure Both (files : Files) (root symbol header : String) where
  lookup : Lookup.Certificate files root
  printed : Certificate files lookup.proc.decl.origin symbol header
  same : lookup.source.doc = printed.source.doc

def both (files : Files) (root symbol header : String) : Except String (Both files root symbol header) := do
  let search ← Lookup.certify files root
  let out ← certify files search.proc.decl.origin symbol header
  if eq : search.source.index = out.source.kept.header.number-1 then
    return ⟨search,out,out.source.same search.source eq⟩
  throw s!"macro '{symbol}' and lookup '{root}' have different declarations"

variable (b : Both files root symbol header) (a : Lookup.Input) (v : UInt64)

theorem Both.byName (mode : b.lookup.source.field = none) :
    Lookup.Returns b.lookup.selected.graph b.lookup.proc a (some v) ↔
      ∃ row ∈ b.printed.expected.rows, row.tag = v.toNat ∧ Lookup.bytes row.name = a.data := by
  rw [b.printed.search b.lookup b.same]
  simp only [Lookup.Origin.keys,mode,Lookup.keysFor,Option.some.injEq]

/-- In the byte-column mode the search returns the tag exactly for an
    equal byte-string argument in that column of the C macro. -/
theorem Both.byLabel (mode : b.lookup.source.field = some label) :
    Lookup.Returns b.lookup.selected.graph b.lookup.proc a (some v) ↔
      ∃ row ∈ b.printed.expected.rows, row.tag = v.toNat ∧ ∃ j : Nat,
        Lookup.ByteField b.printed.source.doc label j ∧ row.attrs[j]? = some (.bytes a.data) := by
  rw [b.printed.search b.lookup b.same]
  simp only [Lookup.Origin.keys,mode,b.same]
  constructor
  · rintro ⟨row,mem,id,key⟩
    obtain ⟨j,_,_,field,_⟩ := Lookup.label_iff.mp key
    exact ⟨row,mem,id,j,field,(b.printed.expected.byte_iff field mem).mp key⟩
  · rintro ⟨row,mem,id,j,field,cell⟩
    exact ⟨row,mem,id,(b.printed.expected.byte_iff field mem).mpr cell⟩

end ViveProofs.Codes.CHeader
