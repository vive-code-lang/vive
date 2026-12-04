-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Bounded
import ViveProofs.Renderer.Views.Group.SpanCopy
import ViveProofs.Renderer.Views.Group.Lanes
import ViveProofs.Renderer.Views.Group.Mapping
import ViveProofs.Renderer.Views.Group.Affine
import ViveProofs.Renderer.Views.Group.Rectangle
import ViveProofs.Renderer.Views.Group.Paint
import ViveProofs.Renderer.Views.Group.Scan
import ViveProofs.Renderer.Views.Group.Preheader
import ViveProofs.Renderer.Views.Ordinal.Activation
import ViveProofs.Renderer.Views.Group.Capacity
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

/-- Evidence available at the selected physical label. A general
    preheader observes the current frame, while the older capacity
    gates refer to parameters captured on entry to the worker. -/
def Offered (f : Member p texts) (start s : Slots) (l : String) : C.Views.Block → Prop
  | .opening _ => False
  | .preheader d => ∀ r : ViewC.Ordinal.Region f.proc f.worker, d = r.gate → l = d.yes → Renderer.Views.Ordinal.Admitted r.spec s
  | b => Allowed (C.Views.offered f.worker.vars l b) start

theorem Offered.extents (ok : Offered f start s l b) : Allowed (C.Views.offered f.worker.vars l b) start := by
  cases b <;> first | exact ok | rfl

theorem Offered.ordinals (ok : Offered f start s l b) (cur : Current im notes policy scope m f start pc s cs loc)
    (fetch : f.worker.fetch loc = some b) (edge : l ∈ b.targets) : Renderer.Views.Ordinal.Running f.proc f.worker policy l pc s cs := by
  refine cur.ordinals.choose cur.live cur.frameWidth fetch edge (by intro o eq; cases eq; cases ok) ?_
  intro r eq pick
  subst b
  exact ok r rfl pick

theorem selectBranch (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc)
    (stack : Stack im notes policy scope m f start ks ls) (site : f.proc.code[pc]? = some ins)
    (fetch : f.worker.fetch loc = some b) (h : Choice root f pc ins b t) :
    ∃ l, (l = t.yes ∨ l = t.no) ∧ Offered f start s l b ∧ Adjustment (C.Views.Program.resolve unit.definitions) im.definition.worker.params.length
      (ordinary (C.Views.Program.resolve unit.definitions) f.worker ⟨l,cs,m.regions⟩ ls)
      (advance (C.Views.Program.resolve unit.definitions) f.worker ⟨loc,cs,m.regions⟩ ls) := by
  let get := C.Views.Program.resolve unit.definitions
  simp only [advance,fetch]
  cases h with
  | spanCopy h => exact ⟨_,.inl rfl,rfl,spanCopy typed cur h⟩
  | lanes h => exact ⟨_,.inl rfl,rfl,lanes typed cur h⟩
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
  | preheader ready =>
    obtain ⟨l,pick,taken⟩ := preheader typed cur ready
    refine ⟨l,taken,?_,?_⟩
    · intro r same yes
      cases same
      exact Renderer.Views.Ordinal.admitted typed cur ready r.separate (yes ▸ pick) r.parsed
    simp only [pick]
    exact .standard .same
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
  | capacity ready spec =>
    obtain ⟨n,count⟩ := estimateRead typed (dispatch im) cur.typed site cur.storage ready
    obtain ⟨_,raw,_⟩ := activeStep (m:=m) (op:=.cmp _ _ _) rfl typed (dispatch im) cur.typed site
    obtain ⟨_,_,rest⟩ := Result.bind_ok raw
    obtain ⟨_,b,_⟩ := Result.bind_ok rest
    obtain ⟨l,pick,edge,extra⟩ := capacity cur spec b count
    exact ⟨l,edge,extra,by simp only [pick]; exact .standard .same⟩
  | bounded spec =>
    obtain ⟨_,_,a,b⟩ := operands typed cur site
    obtain ⟨l,pick,edge,extra⟩ := bounded cur spec a b
    exact ⟨l,edge,extra,by simp only [pick]; exact .standard .same⟩

end ViveProofs.Renderer.Views.Group
