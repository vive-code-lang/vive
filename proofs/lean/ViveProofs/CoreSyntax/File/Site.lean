-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Region

/-! The authored interval of a procedure. The body consists of all
    nonempty tokenized rows after its header and before the first
    standalone end marker. Blank lines and comments keep their source
    positions while contributing no instruction. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source
open Rows (Row)
open Vive.Surface.Frame (TypeNames)

structure Interval (file : Option String) (head : Row) (body : List Row) (d : Declaration) : Prop where
  opening : d.header = headerAt file head
  declared : ∃ p, d.procedure = some p ∧ Header.Declared (visibleHeader (written head)) p
  noEnd : ∀ r ∈ body, written r ≠ ["end"]
  instructions : d.body.toList = retained file body
  sourceName : d.sourceName? = none
  labels : d.sourceSlots = []

def Pending (file : Option String) (seen : List Row) (d : Declaration) :=
  ∃ pre head body, seen = pre ++ head :: body ∧ Interval file head body d

def Site (file : Option String) (rows : List Row) (d : Declaration) :=
  ∃ pre head body last rest, rows = pre ++ head :: (body ++ last :: rest) ∧
    Interval file head body d ∧ written last = ["end"]

theorem Pending.first (h : Declared (headerAt file r) d) : Pending file (seen ++ [r]) d := by
  obtain ⟨p,rfl,parsed⟩ := h
  exact ⟨seen,r,[],rfl,rfl,⟨p,rfl,parsed⟩,by simp,rfl,rfl,rfl⟩

theorem Pending.blank (h : Pending file seen d) (empty : written r = []) : Pending file (seen ++ [r]) d := by
  obtain ⟨pre,head,body,rfl,opening,declared,noEnd,words,src,plain⟩ := h
  exact ⟨pre,head,body++[r],by simp,opening,declared,Unfinished.admit noEnd (by simp [empty]),by simpa [retained,empty] using words,src,plain⟩

theorem Pending.extended (h : Pending file seen d) (full : written r ≠ []) (within : written r ≠ ["end"]) :
    Pending file (seen ++ [r]) (File.extended d (lineAt file r)) := by
  obtain ⟨pre,head,body,rfl,opening,declared,noEnd,words,src,plain⟩ := h
  refine ⟨pre,head,body++[r],by simp,opening,declared,?_,?_,src,plain⟩
  · exact Unfinished.admit noEnd within
  · simp [File.extended,retained,words,full]

theorem Pending.closed (h : Pending file seen d) (close : written r = ["end"]) : Site file (seen ++ [r]) d := by
  obtain ⟨pre,head,body,rfl,i⟩ := h
  exact ⟨pre,head,body,r,[],by simp,i,close⟩

theorem Site.append (h : Site file rows d) (extra : List Row) : Site file (rows ++ extra) d := by
  obtain ⟨pre,head,body,last,rest,rfl,i,marker⟩ := h
  exact ⟨pre,head,body,last,rest++extra,by simp,i,marker⟩

def NamedSite (types : TypeNames) (file : Option String) (rows : List Row) (d : Declaration) :=
  ∃ raw, Site file rows raw ∧ types.coreBody (types.declaration raw) = d

theorem NamedSite.append (h : NamedSite types file rows d) (extra : List Row) : NamedSite types file (rows ++ extra) d := by
  obtain ⟨raw,site,subst⟩ := h
  exact ⟨raw,site.append extra,subst⟩

theorem Pending.signature (h : Pending file seen d) : ∃ p, d.procedure = some p := by
  obtain ⟨_,_,_,_,i⟩ := h
  obtain ⟨p,parsed,_⟩ := i.declared
  exact ⟨p,parsed⟩

theorem Region.procedure (h : Region types file rows d) (proc : ProcedureBlock d) : NamedSite types file rows d := by
  obtain ⟨pre,head,body,tail,first,span,start,inside,done,rfl⟩ := h
  have kind : ProcedureBlock first := (Names.block types (addRows first file body)).mp proc
  have no : first.words.head? ≠ some "frame" := by simp [show first.words.head? = some "proc" from kind]
  rw [Boundary,if_neg no] at done
  obtain ⟨last,rest,rfl,marker⟩ := done
  obtain ⟨_,⟨p,rfl,decl⟩,rfl⟩ := start.procedure kind
  let raw := annotated (headerAt file head) p
  refine ⟨addRows raw file body,⟨pre,head,body,last,rest,span,?_,marker⟩,?_⟩
  · exact ⟨rfl,⟨p,rfl,decl⟩,inside,rfl,rfl,rfl⟩
  · unfold addRows
    rw [Names.append_rows (d := raw) types rfl]

theorem procedure_named (physical : direct text) (cache : Original prepared?)
    (read : Vive.Source.parseCore text file imports prepared? = .ok m)
    (member : d ∈ m.declarations.toList) (proc : ProcedureBlock d) :
    ∃ rows stop, Document text rows stop ∧ NamedSite (scope file imports prepared?).calls.nominals file rows d := by
  obtain ⟨rows,stop,doc,site⟩ := named_region physical cache read member (.inl proc)
  exact ⟨rows,stop,doc,site.procedure proc⟩

theorem procedure_read (format : direct text) (read : Vive.Source.parseCore text file = .ok m)
    (member : d ∈ m.declarations.toList) (proc : ProcedureBlock d) :
    ∃ rows stop, Document text rows stop ∧ Site file rows d := by
  obtain ⟨rows,stop,doc,raw,site,eq⟩ := procedure_named format Original.none read member proc
  change raw = d at eq
  exact ⟨rows,stop,doc,eq ▸ site⟩

theorem procedure_site (format : standalone text) (read : Vive.Source.parse text file = .ok m)
    (member : d ∈ m.declarations.toList) (proc : ProcedureBlock d) :
    ∃ rows stop, Document text rows stop ∧ Site file rows d := by
  rw [standalone_parse format] at read
  exact procedure_read (standalone_direct format) read member proc

end ViveProofs.CoreSyntax.File
