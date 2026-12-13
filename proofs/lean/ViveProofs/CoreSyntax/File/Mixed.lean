-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Plain
import ViveProofs.CoreSyntax.File.Aligned
import ViveProofs.CoreSyntax.File.Walk

/-! Each declaration consumes its authored span in the original row
    sequence. Prepared interface cursors must identify physical rows. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source (coreBodies bodyContext FrameSource FrameInterface Module)
open Vive.Source.Bodies (State Context)
open Vive.Source.Rows (Row)
open Header (bind_iff)

theorem agreement (p : Aligned text (ctx : Context).interfaces) :
    Agreement text ctx.step (Event text ctx) :=
  ⟨fun _ a _ _ _ _ => event_iff a ctx,fun _ a cur _ _ _ h => h.resume p a cur⟩

def Grouped (text : String) (ctx : Context) (shapes : Vive.Surface.Frame.RecordShapes) (m : Module) :=
  ∃ rows stop out, Document text rows stop ∧
    Walk rows (Event text ctx) 0 {blocks := initial ctx.file shapes} out ∧
    out.blocks.current = none ∧ out.blocks.result = m

theorem context_iff (p : Aligned text (ctx : Context).interfaces) :
    ctx.read text shapes = .ok m ↔ Grouped text ctx shapes m := by
  rw [Context.read,bind_iff]
  constructor
  · rintro ⟨out,read,done⟩
    obtain ⟨rows,stop,doc⟩ := Document.exists text
    exact ⟨rows,stop,out,doc,(walk_iff doc (agreement p) .start).mp read,finished_iff.mp done⟩
  · rintro ⟨rows,stop,out,doc,walk,done⟩
    exact ⟨out,(walk_iff doc (agreement p) .start).mpr walk,finished_iff.mpr done⟩

def Mixed (text : String) (file : Option String) (imports : FrameInterface) (prepared : FrameSource)
    (m : Module) :=
  prepared.checkNames imports = .ok () ∧
    Grouped text (bodyContext file imports prepared) (initialShapes imports prepared) m

theorem coreBodies_iff (p : Aligned text prepared.interfaces) : coreBodies text file imports prepared = .ok m ↔
    Mixed text file imports prepared m := by
  unfold coreBodies Mixed
  cases prepared.checkNames imports with
  | error _ => simp [bind,Except.bind]
  | ok u =>
    cases u
    simpa [bind,Except.bind,contextShapes] using
      context_iff (ctx := bodyContext file imports prepared) (shapes := initialShapes imports prepared) p

def Ready (text : String) (p : FrameSource) := Aligned ((p.expansion.map (·.source)).getD text) p.interfaces

def FromPrepared (text : String) (file : Option String) (imports : FrameInterface) (p : FrameSource) (m : Module) :=
  match p.expansion with
  | some e => ∃ raw, Mixed e.source file imports p raw ∧
      {raw with declarations := raw.declarations.map (Vive.Source.locateDeclaration e)} = m
  | none => Mixed text file imports p m

theorem prepared_iff (h : Ready text p) : Vive.Source.parseCore text file imports (some p) = .ok m ↔
    FromPrepared text file imports p m := by
  simp only [Vive.Source.parseCore,pure_bind,FromPrepared]
  cases e : p.expansion
  case none =>
    have bound : Aligned text p.interfaces := by simpa [Ready,e] using h
    exact coreBodies_iff bound
  case some ex =>
    have bound : Aligned ex.source p.interfaces := by simpa [Ready,e] using h
    simp only [←coreBodies_iff bound]
    rcases coreBodies ex.source file imports p with _ | raw <;> simp [Except.mapError,bind,Except.bind,pure,Except.pure]

end ViveProofs.CoreSyntax.File
