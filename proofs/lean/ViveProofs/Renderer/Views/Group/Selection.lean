-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Bounded
import ViveProofs.Renderer.Views.Group.Seeking
import ViveProofs.Renderer.Views.Group.SpanCopy
import ViveProofs.Renderer.Views.Group.Lanes
import ViveProofs.Renderer.Views.Group.Prefix
import ViveProofs.Renderer.Views.Group.Mapping
import ViveProofs.Renderer.Views.Group.Affine
import ViveProofs.Renderer.Views.Group.Rectangle
import ViveProofs.Renderer.Views.Group.Paint
import ViveProofs.Renderer.Views.Group.Scan
import ViveProofs.Renderer.Views.Group.Conditional
import ViveProofs.Renderer.Views.Group.Memmove
import ViveProofs.Renderer.Views.Tiling.Entry

/-! First instruction at a scoped dispatch. Both ordinary and
    counted copies start with the incoming operand values. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open C.Views.Program (advance ordinary inside)
variable {get : C.Views.Program.Resolver} {w : C.Views.Worker}

private theorem opening {t : C.Views.Counted.Loop}
    (ready : opened = some none ∨ ∃ c, opened = some (some c) ∧ CountedLoop.Tracked c w ⟨t.head,cs,m⟩) :
    ∃ l, (l = t.head ∨ l = t.gate.no) ∧ CountedLoop.Follows (ordinary get w ⟨l,cs,m⟩ ls)
      (C.Views.Program.startLoop get w ⟨loc,cs,m⟩ ls C.Views.Packed.portable t opened) := by
  rcases ready with rfl | ⟨c,rfl,track⟩
  · exact ⟨_,.inr rfl,.same⟩
  · have physical := CountedLoop.interior (get:=get) (ks:=ls) track
    rw [track.ordinary] at physical
    exact ⟨_,.inl rfl,physical⟩

variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root} {im : Image p root sym unit cfg extraRule}
variable {f : Member p unit.definitions}

private theorem operands (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc)
    (site : f.proc.code[pc]? = some (.step (.cmp cmp (.reg i) j) y n)) :
    ∃ x z, readArg s (.reg i) = .ok x ∧ readArg s j = .ok z := by
  obtain ⟨_,raw,_⟩ := activeStep (m:=m) (op:=.cmp _ _ _) rfl typed (dispatch im) cur.typed site
  obtain ⟨_,a,rest⟩ := Result.bind_ok raw
  obtain ⟨_,b,_⟩ := Result.bind_ok rest
  exact ⟨_,_,a,b⟩

theorem selectBranch (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc)
    (stack : Stack im notes policy scope m f start ks ls) (site : f.proc.code[pc]? = some ins)
    (fetch : f.worker.fetch loc = some b) (h : Choice root f pc ins b t) :
    ∃ l, (l = t.yes ∨ l = t.no) ∧ Offered f start s l b ∧ Adjustment (C.Views.Program.resolve unit.definitions) im.definition.worker.params.length
      (ordinary (C.Views.Program.resolve unit.definitions) f.worker ⟨l,cs,m.regions⟩ ls)
      (advance (C.Views.Program.resolve unit.definitions) f.worker ⟨loc,cs,m.regions⟩ ls) := by
  let get := C.Views.Program.resolve unit.definitions
  by_cases k : ViewC.Projection.conditional b
  · obtain ⟨l,arm,provided,eq⟩ := selectConditional (get:=get) (ls:=ls) typed cur site fetch h k
    exact ⟨l,arm,provided,by rw [eq]; exact .standard .same⟩
  simp only [advance,fetch]
  cases h with
  | seeking h => exact ⟨_,.inl rfl,rfl,seeking typed cur h⟩
  | spanCopy h => exact ⟨_,.inl rfl,rfl,spanCopy typed cur h⟩
  | lanes h => exact ⟨_,.inl rfl,rfl,lanes typed cur h⟩
  | prefixScan h => exact ⟨_,.inl rfl,rfl,prefixScan typed cur stack h true⟩
  | scan check =>
    obtain ⟨_,_,a,b⟩ := operands typed cur site
    obtain ⟨l,h,step⟩ := scan cur stack check a b
    exact ⟨l,h,rfl,.standard step⟩
  | copying check => exact ⟨_,.inl rfl,rfl,copying typed cur stack site fetch check⟩
  | rectangle check => exact ⟨_,.inl rfl,rfl,rectangle typed cur check⟩
  | affine check => exact ⟨_,.inl rfl,rfl,affine typed cur stack check⟩
  | mapping check => exact ⟨_,.inl rfl,rfl,mapping typed cur stack site fetch check⟩
  | paint check =>
    obtain ⟨_,_,a,b⟩ := operands typed cur site
    exact ⟨_,.inl rfl,rfl,.standard (paint cur check a b)⟩
  | preheader _ => contradiction
  | gate ready =>
    obtain ⟨l,pick,taken⟩ := chooses typed (dispatch im) cur.typed site cur.storage ready
    refine ⟨l,taken,rfl,?_⟩
    simp only [pick]
    exact .standard .same
  | loop shape =>
    obtain ⟨_,_,a,b⟩ := operands typed cur site
    obtain ⟨l,edge,ok⟩ := opening (get:=get) (ls:=ls) (loc:=loc) (m:=m.regions)
      (CountedLoop.opening shape (cur.storage.wideWord shape.1.1 a) (cur.storage.wideWord shape.1.2.1 b))
    exact ⟨l,edge,rfl,.standard ok⟩
  | tile strip match_ shape view =>
    obtain ⟨_,_,a,b⟩ := operands typed cur site
    obtain ⟨l,edge,ok⟩ := opening (get:=get) (ls:=ls) (loc:=loc) (m:=m.regions)
      (Tile.opening match_ shape (cur.storage.wideWord shape.1.1 a) (cur.storage.wideWord shape.1.2.1 b) fun item mem => lengthAvailable cur (view item mem))
    exact ⟨l,edge,rfl,.standard ok⟩
  | memmove check =>
    obtain ⟨l,edge,ok⟩ := memmove typed cur site check
    exact ⟨l,edge,rfl,ok⟩
  | relocate check => exact ⟨_,.inl rfl,rfl,relocate typed cur site check⟩
  | capacity _ _ => contradiction
  | bounded spec =>
    obtain ⟨_,_,a,b⟩ := operands typed cur site
    obtain ⟨l,pick,edge,extra⟩ := bounded cur spec a b
    exact ⟨l,edge,extra,by simp only [pick]; exact .standard .same⟩

end ViveProofs.Renderer.Views.Group
