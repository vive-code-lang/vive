-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Projection.Splice
import ViveProofs.CoreSyntax.File.Fields

/-! Each contribution stays at its original position until lexical sorting.
    An invocation contributes the projection of its expanded physical lines. -/
namespace ViveProofs.Parser.Family.Projection
open Vive.Surface.Frame Vive.Surface.Frame.CodeProjection
open Vive.Core.Result (bind_ok of_mapError)

def physical (text : String) := (text.splitOn "\n").toArray

theorem physical_member (h : row ∈ bodyRows lines 1 sources) :
    ∃ i, ∃ hi : i < lines.size, ∃ fragment, row = {text:=lines[i],origin:={number:=i+1,fragment}} := by
  obtain ⟨⟨s,n⟩,hit,eq⟩ := List.mem_filterMap.mp h
  dsimp only at eq
  split at eq <;> try contradiction
  obtain ⟨j,idx⟩ := List.mem_iff_getElem?.mp hit
  rw [List.getElem?_zipIdx] at idx
  obtain ⟨_,source,rfl_⟩ := Option.map_eq_some.mp idx
  cases rfl_
  obtain ⟨live,rfl⟩ := List.getElem?_eq_some_iff.mp source
  have bound : j < lines.size := by simpa using live
  refine ⟨_,bound,row.origin.fragment,?_⟩
  cases eq
  simp [Nat.add_comm]

/-- The first selector retains the same owner as in the fragment's physical
    rows. Later selections can also inherit keys from the enclosing row. -/
theorem fragment_selector (codes : Codes) (src : Vive.Surface.Frame.Expansion) (lines : Array String) (t : Vive.Surface.Site) :
    let s : FamilyOutput.InstanceScope := {source? := some (.fragment src.sites,lines)}
    (s.codes {codes with fragmentSites := src.sites}).definition? t = (fragmentScope codes src).definition? t := by
  let owners := src.sites[t.sourceLine-1]?.bind (·.owner? t.sourceColumn)
  change ((owners.map (fun d => {modules:=[(0,d)] : LocalKey})).bind fun role =>
    (role.modules.lookup 0).bind (fun owner => codes.declaration? owner.file)) =
    (owners.bind fun owner => (owner.instance?.bind (({} : Std.HashMap Nat Vive.Source.FileExports)[·]?)) <|>
       codes.declaration? owner.file)
  cases owners with
  | none => rfl
  | some owner => cases h : owner.instance? <;> simp [h,List.lookup]

def FragmentPiece (grouped : Bool) (path : String) (codes : Codes) (parent r : ExpandedRow) :=
  r = parent ∨ ∃ src : Vive.Surface.Frame.Expansion, ∃ ys : List ExpandedRow,
    let rows := bodyRows (physical src.source) 1 src.sites
    let scope : FamilyOutput.InstanceScope := {source? := some (.fragment src.sites,physical src.source)}
    Rows grouped {codes with fragmentSites := src.sites} path (physical src.source) (continuations rows) scope none 2 rows ys ∧
    ∃ y ∈ ys, r = contributed grouped src.sites parent.origin.number y

theorem piece (h : contribution grouped path fs codes move parent body = .ok rs) (mem : r ∈ rs.toList) :
    FragmentPiece grouped path codes parent r := by
  unfold contribution at h
  obtain ⟨read,_,h⟩ := bind_ok h
  cases read with
  | none => cases h; exact .inl (by simpa using mem)
  | some src =>
    obtain ⟨raw,done,h⟩ := bind_ok h
    cases h
    rw [headers_eq] at done
    obtain ⟨ys,rows,eq⟩ := emitted (of_mapError done) (by
      intro r hit
      obtain ⟨i,hi,_,rfl⟩ := physical_member hit
      simpa using hi)
    have eq' : raw.toList = ys := eq
    rw [Array.toList_map,eq'] at mem
    obtain ⟨y,hit,rfl⟩ := List.mem_map.mp mem
    rw [ViveProofs.CoreSyntax.File.fields_eq] at rows
    exact .inr ⟨src,ys,rows,y,hit,rfl⟩

private theorem places {rs : List ExpandedRow} (h : contribute grouped path fs codes lines sites move rs acc = .ok out)
    (mem : r ∈ out.toList) : r ∈ acc.toList ∨ ∃ item ∈ rs, FragmentPiece grouped path codes item r := by
  cases rs with
  | nil =>
    rw [contribute] at h
    · cases h; exact .inl mem
    · simp
  | cons x tail =>
    rw [contribute] at h
    dsimp only at h
    split at h
    · generalize eq : tail.span (follows sites true (indent x)) = pair at h
      obtain ⟨body,next⟩ := pair
      have cut := CoreSyntax.cut_iff.mp eq
      obtain ⟨fresh,ok,more⟩ := bind_ok h
      rcases places more mem with first|⟨y,hm,linked⟩
      · rw [Array.toList_append] at first
        rcases List.mem_append.mp first with old|new
        · exact .inl old
        · exact .inr ⟨x,.head _,piece ok new⟩
      · exact .inr ⟨y,.tail _ (cut.source.symm ▸ List.mem_append_right _ hm),linked⟩
    · rcases places h mem with first | ⟨y,hm,linked⟩
      · rw [Array.push_toList] at first
        rcases List.mem_append.mp first with old|new
        · exact .inl old
        · exact .inr ⟨x,.head _,Or.inl (List.mem_singleton.mp new)⟩
      · exact .inr ⟨y,.tail _ hm,linked⟩
termination_by rs.length
decreasing_by
  all_goals subst_vars
  · simp
  · rw [cut.source,List.length_cons,List.length_append]; omega

theorem fragmentSource (h : fragments grouped path fs codes lines sites move rs = .ok out) (mem : r ∈ out.toList) :
    ∃ item ∈ rs.toList, FragmentPiece grouped path codes item r := by
  unfold fragments at h
  split at h
  · simp only [pure_bind] at h
    exact (places h mem).resolve_left (by simp)
  · cases h
    exact ⟨r,mem,Or.inl rfl⟩

def Piece (grouped : Bool) (path : String) (books : FamilyColumns.Scope) (parent r : ExpandedRow) :=
  ∃ before, FragmentPiece grouped path books.codes parent before ∧ Rewritten books before r

theorem materialized (h : materialize grouped path fs codes lines sites move rs = .ok out) (mem : r ∈ out.toList) :
    ∃ item ∈ rs.toList, Piece grouped path codes item r := by
  unfold materialize at h
  obtain ⟨expanded,frags,h⟩ := bind_ok h
  have order : CoreSyntax.Layouts.Matches (Rewritten codes) expanded.toList out.toList := by
    split at h
    · exact CoreSyntax.Layouts.Matches.array (fun _ _ => rewritten) (of_mapError h)
    · cases h; exact CoreSyntax.Layouts.Matches.refl (fun _ => .inl rfl) _
  obtain ⟨before,here,joined⟩ := order.member mem
  obtain ⟨item,source,frag⟩ := fragmentSource frags here
  exact ⟨item,source,before,frag,joined⟩

theorem Piece.site (h : Piece grouped path codes parent r) :
    r = parent ∨ ∃ role, r.origin = {number:=parent.origin.number,role} := by
  obtain ⟨before,frag,join⟩ := h
  rcases frag with rfl | ⟨_,_,_,_,_,rfl⟩ <;>
    rcases join with rfl | ⟨_,_,rfl⟩ <;>
    first | exact Or.inl rfl | exact Or.inr ⟨_,rfl⟩

end ViveProofs.Parser.Family.Projection
