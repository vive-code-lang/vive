-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Plain
import ViveProofs.CoreSyntax.File.Aligned
import ViveProofs.CoreSyntax.File.Walk

/-! Interpret a mixed Core file by indices in its original row sequence.
    Each logical or braced declaration consumes precisely its authored
    span. The prepared interface cursor must identify a physical row.
    The final pass either retains the captured bodies or lowers values. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source (coreBodies bodyContext FrameSource FrameInterface Module)
open Vive.Source.Bodies (State Context)
open Vive.Source.Rows (Row)
open Header (bind_iff)

theorem agreement (p : Aligned text (ctx : Context).interfaces) :
    Agreement text ctx.step (Event text ctx) :=
  ⟨fun _ a _ _ _ _ => event_iff a ctx,fun _ a cur _ _ _ h => h.resume p a cur⟩

def Finish (ctx : Context) (s : State) (m : Module) (saved : Vive.Source.Embedded) :=
  s.blocks.current = none ∧
  if ctx.retain then s.blocks.result = m ∧ s.embedded = saved
  else saved = {} ∧
    if s.embedded.values.isEmpty then s.blocks.result = m
    else ∃ ds, Vive.Surface.lowerFramedBodies ctx.path ctx.file s.blocks.result.declarations s.embedded.values ctx.calls = .ok ds ∧
      {s.blocks.result with declarations := ds} = m

theorem finish_eq (ctx : Context) (s : State) : ctx.finish s = .ok (m,saved) ↔ Finish ctx s m saved := by
  simp only [Context.finish,bind_iff,finished_iff,Finish]
  cases ctx.retain <;> cases s.embedded.values.isEmpty <;>
    simp [bind_iff,pure,Except.pure,←and_assoc,exists_and_right]
  all_goals simp [eq_comm,and_assoc,and_comm,and_left_comm]

def Grouped (text : String) (ctx : Context) (shapes : Vive.Surface.Frame.RecordShapes) (m : Module)
    (saved : Vive.Source.Embedded) :=
  ∃ rows stop out, Document text rows stop ∧
    Walk rows (Event text ctx) 0 {blocks := initial ctx.file shapes} out ∧ Finish ctx out m saved

theorem context_iff (p : Aligned text (ctx : Context).interfaces) :
    ctx.read text shapes = .ok (m,saved) ↔ Grouped text ctx shapes m saved := by
  rw [Context.read,bind_iff]
  constructor
  · rintro ⟨out,read,done⟩
    obtain ⟨rows,stop,doc⟩ := Document.exists text
    exact ⟨rows,stop,out,doc,(walk_iff doc (agreement p) .start).mp read,(finish_eq ..).mp done⟩
  · rintro ⟨rows,stop,out,doc,walk,done⟩
    exact ⟨out,(walk_iff doc (agreement p) .start).mpr walk,(finish_eq ..).mpr done⟩

def Mixed (text : String) (file : Option String) (imports : FrameInterface) (prepared : FrameSource)
    (retain : Bool) (m : Module) (saved : Vive.Source.Embedded) :=
  prepared.checkNames imports = .ok () ∧
    Grouped text (bodyContext file imports prepared retain) (initialShapes imports prepared) m saved

theorem coreBodies_iff (p : Aligned text prepared.interfaces) : coreBodies text file imports prepared retain = .ok (m,saved) ↔
    Mixed text file imports prepared retain m saved := by
  unfold coreBodies Mixed
  cases prepared.checkNames imports with
  | error _ => simp [bind,Except.bind]
  | ok u =>
    cases u
    simpa [bind,Except.bind,contextShapes] using
      context_iff (ctx := bodyContext file imports prepared retain) (shapes := initialShapes imports prepared) p

def Ready (text : String) (p : FrameSource) := Aligned ((p.expansion.map (·.source)).getD text) p.interfaces

def FromPrepared (text : String) (file : Option String) (imports : FrameInterface) (p : FrameSource) (m : Module) :=
  match p.expansion with
  | some e => ∃ raw saved, Mixed e.source file imports p false raw saved ∧
      {raw with declarations := raw.declarations.map (Vive.Source.locateDeclaration e)} = m
  | none => ∃ saved, Mixed text file imports p false m saved

theorem prepared_iff (h : Ready text p) : Vive.Source.parseCore text file imports (some p) = .ok m ↔
    FromPrepared text file imports p m := by
  simp only [Vive.Source.parseCore,pure_bind,FromPrepared]
  cases e : p.expansion
  case none =>
    have bound : Aligned text p.interfaces := by simpa [Ready,e] using h
    simp only [←coreBodies_iff bound]
    rcases coreBodies text file imports p false with _ | ⟨raw,saved⟩ <;> simp [Functor.map,Except.map]
  case some ex =>
    have bound : Aligned ex.source p.interfaces := by simpa [Ready,e] using h
    simp only [←coreBodies_iff bound]
    rcases coreBodies ex.source file imports p false with _ | ⟨raw,saved⟩ <;> simp [Except.mapError,bind,Except.bind,pure,Except.pure]

end ViveProofs.CoreSyntax.File
