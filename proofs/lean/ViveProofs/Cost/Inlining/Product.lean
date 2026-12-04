-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inlining.Rebuild
import ViveProofs.Cost.Inlining.History

/-! The compiled product is the input preamble followed by the required physical frames in their canonical emission order. -/
namespace ViveProofs.Cost.Inlining

open Vive Vive.Source Vive.Surface.Export Vive.Surface.Export.Inlining
open Worklist (weight)

open Vive.Surface.Export.Retained
open Analysis.Worklist (Run Front)

open Surface.CallPlan (Mode)

abbrev plan (i : Input) (g : Graph) (m : Mode) :=
  let reason := choose g i.entry m
  context i g reason.selected (reason.foldLeaves m) (emissionOrder i g)

def retained (i : Input) (g : Graph) (frames : Frames) :=
  (emissionOrder i g).filter frames.required.contains

abbrev publicBody (i : Input) (g : Graph) (symbol : Option String) (frames : Frames) :=
  publish i symbol.isSome frames (symbolMap i (Export.requested symbol) (retained i g frames))

def definitions (i : Input) (g : Graph) (symbol : Option String) (frames : Frames) :=
  (retained i g frames).map (publicBody i g symbol frames)

abbrev ReadyPlan (i : Input) (g : Graph) (m : Mode) (sym : Option String) (frames : Frames) :=
  discover (plan i g m) i.entry sym.isSome = .ok frames

def image (i : Input) (g : Graph) (m : Mode) (symbol : Option String) (frames : Frames) :=
  let decls := i.preamble ++ (definitions i g symbol frames).toArray
  render (Export.requested symbol) decls ((choose g i.entry m).report m g.source i.entry) i.sourceFiles

private theorem append_map (f : α → β) (names : List α) (init : Array β) :
    names.foldl (fun ds x=>ds.push (f x)) init = init ++ (names.map f).toArray := by
  induction names generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,List.map_cons]
    apply Array.toList_inj.mp
    simp

theorem final_order (i : Input) (g : Graph) (s : Option String) (frames : Frames) :
    declarations i (Export.requested s) s.isSome frames (retained i g frames) =
      i.preamble ++ (definitions i g s frames).toArray := append_map _ _ _

theorem turns (i : Input) (g : Graph) (m : Mode) (s : Option String) :
    Export.Emitted i g m s (choose g i.entry m) product ↔
      ∃ frames, ReadyPlan i g m s frames ∧ product = image i g m s frames := by
  constructor
  · rintro ⟨rows,ok,rfl⟩
    obtain ⟨parts,known,out⟩ := Core.Result.bind_ok ok
    have eq : declarations i (Export.requested s) s.isSome parts (retained i g parts) = rows := Except.ok.inj out
    rw [final_order] at eq
    exact ⟨parts,known,by unfold image; rw [eq]⟩
  rintro ⟨parts,ok,rfl⟩
  refine ⟨_,?_,rfl⟩
  unfold emitPlan
  dsimp only
  change (discover (plan i g m) i.entry s.isSome >>= fun frames =>
    pure (declarations i (Export.requested s) s.isSome frames (retained i g frames))) = _
  unfold ReadyPlan at ok
  rw [ok]
  exact congrArg Except.ok (final_order ..)

theorem product (i : Input) (m : Mode) (s : Option String) (out : Product) :
    produce i m s = .ok out ↔ ∃ g parts, Export.Prepared i g ∧ Export.Available i g s ∧
      ReadyPlan i g m s parts ∧ out = image i g m s parts := by
  rw [Export.produces_iff]
  constructor
  · rintro ⟨g,r,p,v,h,e⟩
    rw [←(Export.selection p m r).mpr h] at e
    obtain ⟨parts,ok,eq⟩ := (turns ..).mp e
    exact ⟨g,parts,p,v,ok,eq⟩
  rintro ⟨g,parts,p,v,ok,rfl⟩
  exact ⟨g,_,p,v,(Export.selection p m _).mp rfl,(turns ..).mpr ⟨parts,ok,rfl⟩⟩

theorem installed (ready : Export.Prepared i g) : i.entry ∈ (plan i g m).declarations := by
  change i.entry ∈ g.decls
  simp [ready.decls,Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,ready.root]

theorem succeeds (i : Input) (m : Mode) (s : Option String) :
    (∃ out, produce i m s = .ok out) ↔ ∃ g, Export.Prepared i g ∧ Export.Available i g s ∧
      ∀ n, Follow (plan i g m) i.entry s.isSome n → Supported (plan i g m) i.entry s.isSome n := by
  constructor
  · rintro ⟨out,ok⟩
    obtain ⟨g,parts,p,v,hit,_⟩ := (product ..).mp ok
    exact ⟨g,p,v,(ready_iff (installed p)).mp ⟨parts,hit⟩⟩
  rintro ⟨g,p,v,rows⟩
  obtain ⟨parts,found⟩ := (ready_iff (installed p)).mpr rows
  exact ⟨_,(product ..).mpr ⟨g,parts,p,v,found,rfl⟩⟩

variable {frames : Frames}

theorem retained_iff (p : Export.Prepared i g) (ok : ReadyPlan i g m symbol frames) (name : String) :
    name ∈ retained i g frames ↔
      CallPlan.Reaches (Export.physicalCalls i) i.entry name ∧ Follow (plan i g m) i.entry symbol.isSome name := by
  rw [retained,List.mem_filter,Export.order p,←Std.HashSet.mem_iff_contains,(complete ok).required_iff]

theorem root_first (ok : ReadyPlan i g m symbol frames) : ∃ tail, retained i g frames = i.entry :: tail := by
  have active := Std.HashSet.mem_iff_contains.mp (((complete ok).required_iff i.entry).mpr .root)
  simp only [retained,emissionOrder,List.filter_cons,active,if_true]
  exact ⟨_,rfl⟩

theorem image_declarations (i : Input) (g : Graph) (m : Mode) (sym : Option String) (parts : Frames) :
    (image i g m sym parts).declarations.toList = i.preamble.toList ++ definitions i g sym parts := by
  unfold image
  rw [(Export.rendered ..).2.1]
  simp

theorem public_size (ok : frames.bodies[n]? = some d) :
    (publicBody i g sym frames n).body.size = d.body.size := by
  simp only [publicBody,publish,definition,renamed,Array.size_map,read_decl ok]

end ViveProofs.Cost.Inlining
