-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Authorship.Aligned
import ViveProofs.Parser.Family.Authorship.Template
import ViveProofs.Parser.Family.Composed.Emission

/-! A nested copy keeps the source ordinal obtained by adding its
    parent's start to the child interval. Repeated selection, named
    application, and mode restoration preserve a valid authored
    location for every emitted row. -/
namespace ViveProofs.Parser.Family
open Vive.Source (Files Texts)
open Vive.Surface.Frame (RowOrigin ExpandedRow DeclarationFamily DeclarationFamilies FamilyBody)
namespace Authorship
open CoreSyntax.Comments (Input)
open Composed (line Task Piece Child)

def Captured (src : String) (body : FamilyBody) :=
  Padded body ∧ ∀ j, (live : j < body.rows.size) → ∃ raw, Field src (line body j) raw ∧ raw.length = body.rows[j].length

private theorem region (part : Body lines first body) (input : Input src lines) : Captured src body := by
  have := part.1
  subst first
  refine ⟨fun _ live => Assembly.aligned part live,?_⟩
  intro j live
  obtain ⟨raw,pos,len⟩ := part.authored input live
  exact ⟨raw,⟨Nat.zero_lt_succ _,pos⟩,len.symm⟩

theorem Captured.site (h : Captured text body) (live : i < body.rows.size) : Site text (line body i) := by
  obtain ⟨raw,pos,_⟩ := h.2 i live; exact ⟨raw,pos⟩

theorem Captured.nested (h : Captured text body) (live : i < body.rows.size) (child : Child codes path body env i b) :
    Captured text b.body := by
  refine ⟨padded child h.1,?_⟩
  intro j inside
  obtain ⟨at_,eq⟩ := child.member live inside
  obtain ⟨raw,pos,len⟩ := h.2 _ at_
  have hi := child.bounds live
  have loc : line body (b.body.first-body.first+j) = line b.body j := by unfold line; omega
  exact ⟨raw,loc ▸ pos,by rw [eq,Body.visible_length,len]⟩

theorem Captured.copy (h : Captured text body) (live : i < body.rows.size) (copy : Composed.Copy path body env i r) :
    Output.Located text body.rows[i] {number:=line body i} r := by
  have eq := Assembly.expandLine_iff.mpr copy
  rw [getElem!_pos body.rows i live] at eq
  obtain ⟨segs,_,map⟩ := ((Assembly.rendered_iff (h.1 i live)).mp eq).mapping
  obtain ⟨raw,pos,width⟩ := h.2 _ live
  exact ⟨raw,segs,pos.2,width,copy.origin.2,copy.origin.1,map.authored⟩

def template : Task → FamilyBody
  | .copies b .. => b.body
  | .rows body .. => body

private theorem trace (h : Composed.Trace r task prior rows) (source : Captured text (template task))
    (written : ∀ {body env i mode xs}, Captured text body → i < body.rows.size → r.piece body env i mode xs → All texts path xs)
    (restore : ∀ {n}, Site text n → ∀ a b, All texts path (Output.marks (r.writer.site.getD n) a b)) : All texts path rows := by
  induction h with
  | empty | end_ => simp [All]
  | copy _ _ _ left right => exact (left source).append (right source)
  | emit live _ one _ _ rest => exact (written source live one).append (rest source)
  | nest live _ child _ _ _ _ inner rest =>
    exact ((inner (source.nested live child)).append (restore (source.site live) _ _)).append (rest source)

private theorem templateSource (h : Collection.Origin d.file text key d) : Captured text (Composed.definition d) := by
  obtain ⟨_,part,input,body,rows,depth,_⟩ := h.body
  have found := region body input
  simpa only [Captured,Padded,line,Composed.definition,rows,depth,body.1] using found

theorem repeated (h : Composed.Expanded codes u n prior rows) (defs : Scope texts fs) (found : fs[u.name]? = some u.family)
    (home : (path,text) ∈ texts) (site : Site text n) : All texts path rows := by
  obtain ⟨body_,_,walk,_,rfl⟩ := h
  obtain ⟨src,at_,origin⟩ := defs _ _ found
  have center : All texts path body_ := by
    refine trace walk (templateSource origin) ?_ (fun _ => marks home site)
    rintro body env i mode xs capture live ⟨r,copy,rfl⟩ x hit
    rw [List.mem_singleton.mp hit]
    obtain ⟨raw,ps,pos,len,no,_,map⟩ := capture.copy live copy
    have stamped : Output.Located src body.rows[i] {number:=line body i,file:=some u.family.file}
        (Composed.recorded u.family.file r) :=
      ⟨raw,ps,pos,len,no,rfl,⟨map.fragment,map.source,map.output,map.column⟩⟩
    exact located stamped (Nat.zero_lt_succ _) rfl at_
  exact ((marks home site _ _).append center).append (marks home site _ _)

theorem composed (h : Composed.Plan codes path fs mask b prior rows) (parent : Body lines i b.body)
    (input : Input text lines) (defs : Scope texts fs) (home : (path,text) ∈ texts) : All texts path rows := by
  refine trace h (region parent input) ?_ (fun site => marks home site)
  intro body env j mode xs read live item
  cases item with
  | row _ hit =>
    intro x mem
    rw [List.mem_singleton.mp mem]
    exact located (read.copy live hit) (Nat.zero_lt_succ _) rfl home
  | named _ _ use_ made =>
    rcases made with ⟨_,expanded⟩ | ⟨_,flat⟩
    · exact repeated expanded defs use_.resolves.1 home (read.site live)
    · exact named flat defs use_.resolves.1 home (read.site live)

end Authorship

end ViveProofs.Parser.Family
