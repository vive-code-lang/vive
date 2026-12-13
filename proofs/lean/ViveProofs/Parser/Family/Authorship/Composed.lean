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

theorem Captured.nested (h : Captured text body) (child : Child body first f b) :
    Captured text b.body := by
  refine ⟨padded child h.1,?_⟩
  intro j inside
  obtain ⟨at_,eq⟩ := child.member inside
  obtain ⟨raw,pos,len⟩ := h.2 _ at_
  have hi := child.bounds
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
  | .rows body .. | .group body .. => body

theorem assemblyLeaf (home : (file,text) ∈ texts)
    (emits : Staged.Output (Vive.Surface.Frame.FamilyAssembly.leafUse file lines i stop codes first indent env) "" rows)
    (authored : ∀ j, (h : i+j < lines.size) → ∃ raw, Field text (first+j) raw ∧ raw.length = lines[i+j].length) :
    All texts path rows := by
  intro r hit
  obtain ⟨_,_,written⟩ := emits
  obtain ⟨_,at_⟩ := List.mem_iff_getElem?.mp hit
  obtain ⟨p,_,output⟩ := written.member at_
  let j := p.slot.val
  have inside : j < (lines.extract i stop).size := p.slot.isLt
  have live : i+j < lines.size := by rw [Array.size_extract] at inside; omega
  obtain ⟨raw,pos,len⟩ := authored _ live
  obtain ⟨ps,map⟩ := output.mapping
  let site : RowOrigin := {number:=first+j,file:=some file}
  have result : Output.Located text (lines.extract i stop)[j]! site r := by
    refine ⟨raw,ps,pos.2,?_,output.origin.2,output.origin.1,map⟩
    rwa [getElem!_pos (lines.extract i stop) j inside,Array.getElem_extract]
  exact located result pos.1 rfl home

private theorem trace (h : Composed.Trace r task prior rows) (home : (r.writer.path,text) ∈ texts) (source : Captured text (template task))
    (written : ∀ {body env i mode xs}, Captured text body → i < body.rows.size → r.piece body env i mode xs → All texts path xs)
    (restore : ∀ {n}, Site text n → ∃ src, (path,src) ∈ texts ∧ Site src (r.writer.site.getD n)) : All texts path rows := by
  induction h with
  | empty | end_ => simp [All]
  | copy _ _ _ left right => exact (left source).append (right source)
  | unmarked _ _ ih => exact ih source
  | @marked body _ n _ _ _ _ yes _ _ ih =>
    unfold Vive.Surface.Frame.FamilyOutput.Writer.groupSite? at yes
    split at yes
    · rename_i found
      cases Option.some.inj yes
      have live : 0 < body.rows.size := by
        apply Nat.pos_of_ne_zero
        intro no
        have empty : body.rows = #[] := Array.size_eq_zero_iff.mp no
        simp [empty] at found
      obtain ⟨src,member,site⟩ := restore (source.site live)
      exact (((enter member site).append (ih source)).append (dedent member site)).append (marks member site _ _)
    · cases yes
  | @assembly i body _ _ _ _ _ _ _ _ _ _ emits _ _ rest =>
    refine (assemblyLeaf home emits ?_).append (rest source)
    intro j live
    have same : body.first+i+1+j = line body (i+j) := by unfold line; omega
    rw [same]
    exact source.2 _ live
  | emit live _ _ one _ _ rest => exact (written source live one).append (rest source)
  | local_ _ _ _ rest => exact rest source
  | @nest i body _ _ _ _ _ _ _ before _ _ _ _ live _ child _ opening _ _ _ _ inner rest =>
    obtain ⟨src,member,site⟩ := restore (source.site live)
    have start : All texts path before := by
      unfold Composed.Opening at opening
      split at opening
      · exact written source live opening
      · simp [opening,All]
    have stop : All texts path (Composed.closing (Composed.grouped body r.writer.mask i) (r.writer.site.getD (line body i))) := by
      unfold Composed.closing
      split
      · exact dedent member site
      · simp [All]
    exact ((start.append ((inner (source.nested child)).append stop)).append (marks member site _ _)).append (rest source)

private theorem templateSource (h : Collection.Origin d.file text key d) : Captured text (Composed.definition d) := by
  obtain ⟨_,part,input,body,rows,depth,_⟩ := h.body
  have found := region body input
  simpa only [Captured,Padded,line,Composed.definition,rows,depth,body.1] using found

theorem repeated (h : Composed.Expanded codes u n prior rows) (defs : Scope texts fs) (found : Declared.Present fs u.name u.family)
    (home : (path,text) ∈ texts) (site : Site text n) : All texts path rows := by
  obtain ⟨body_,_,walk,_,rfl⟩ := h
  obtain ⟨src,at_,_,origin⟩ := defs _ _ found
  have center : All texts path body_ := by
    refine trace walk at_ (templateSource origin) ?_ (fun _ => ⟨_,home,site⟩)
    rintro body env i mode xs capture live ⟨r,copy,rfl⟩ x hit
    rw [List.mem_singleton.mp hit]
    obtain ⟨raw,ps,pos,len,no,_,map⟩ := capture.copy live copy
    let out := env.record u.family.file body.rows[i]! r
    have stamped : Output.Located src body.rows[i]
        {number:=line body i, file:=some u.family.file, fragment:=out.origin.fragment} out :=
      ⟨raw,ps,pos,len,no,rfl,⟨rfl,map.source,map.output,map.column⟩⟩
    exact located stamped (Nat.zero_lt_succ _) rfl at_
  exact ((marks home site _ _).append center).append (marks home site _ _)

theorem composed (h : Composed.Plan codes path fs mask b prior rows) (parent : Body lines i b.body)
    (input : Input text lines) (defs : Scope texts fs) (home : (path,text) ∈ texts) : All texts path rows := by
  refine trace h home (region parent input) ?_ (fun site => ⟨_,home,site⟩)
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
