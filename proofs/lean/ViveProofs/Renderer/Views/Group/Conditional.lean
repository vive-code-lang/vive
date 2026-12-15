-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Preheader
import ViveProofs.Renderer.Views.Ordinal.Activation
import ViveProofs.Renderer.Views.Group.Occupancy
import ViveProofs.Renderer.Views.Group.Capacity
import ViveProofs.Renderer.Views.Group.Order

/-! A scoped conditional dispatch reads complete input words.
    The selected arm observes the same preheader operands with
    exact locals or a private word-demand projection. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open C.Views.Program (advance ordinary)
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root} {im : Image p root sym unit cfg extraRule}
variable {f : Member p unit.definitions} {projection : Option (ViewC.Projection.Body cfg f)}

/-- Evidence available at the selected physical label. A general
    preheader observes the current frame, while the older capacity
    gates refer to parameters captured on entry to the worker. -/
def Offered (f : Member p texts) (start s : Slots) (l : String) : C.Views.Block → Prop
  | .opening _ => False
  | .preheader d => ∀ r : ViewC.Ordinal.Region f.proc f.worker, d = r.gate → l = d.yes → Renderer.Views.Ordinal.Admitted r.spec s
  | b => Allowed (C.Views.offered f.worker.vars l b) start

theorem Offered.extents (ok : Offered f start s l b) : Allowed (C.Views.offered f.worker.vars l b) start := by
  cases b <;> first | exact ok | rfl

theorem Offered.ordinals (ok : Offered f start s l b) (cur : Current im notes policy scope m f start pc s cs loc projection)
    (fetch : f.worker.fetch loc = some b) (edge : l ∈ b.targets) (ordinary : Hoisted.skips b) : Renderer.Views.Ordinal.Tracking f.proc f.worker policy l pc s cs := by
  refine ⟨?_,Hoisted.Running.absent fetch edge ordinary⟩
  refine cur.ordinals.counted.choose cur.live cur.frameWidth fetch edge (by intro o eq; cases eq; cases ok) ?_
  intro r eq pick
  subst b
  exact ok r rfl pick

theorem Current.selected (cur : Current im notes policy scope m f start pc s c loc projection)
    (fetch : f.worker.fetch loc = some b) (choice : Choice root f pc ins b t) (edge : l ∈ b.targets)
    (here : C.Views.Control.Attached f.worker l pc) (ok : Offered f start s l b) :
    Current im notes policy scope m f start pc s c l projection :=
  {cur with
    live := here
    gates := carryExtent cur.gates fetch edge ok.extents
    pins := Loans.stay fetch edge cur.pins
    ordinals := ok.ordinals cur fetch edge (by cases choice <;> rfl)
    memos := cur.retain fetch edge (by cases choice <;> rfl)}

/-- A conditional dispatch carries the current C frame unchanged to
    one of its two labels. -/
def conditional (b : C.Views.Block) := b matches .preheader _ | .capacity _ | .gate _

theorem selectConditional {get : C.Views.Program.Resolver} (typed : Core.Typing.WellTyped p root notes)
    (cur : Current im notes policy scope m f start pc s cs loc projection)
    (site : f.proc.code[pc]? = some ins) (fetch : f.worker.fetch loc = some b)
    (h : Choice root f pc ins b t) (kind : conditional b) :
    ∃ l, (l = t.yes ∨ l = t.no) ∧ Offered f start s l b ∧
      advance get f.worker ⟨loc,cs,m.regions⟩ ls = ordinary get f.worker ⟨l,cs,m.regions⟩ ls := by
  simp only [advance,fetch]
  cases h <;> try contradiction
  case gate ready =>
    obtain ⟨l,pick,taken⟩ := chooses typed (dispatch im typed) cur.typed site cur.storage (operandExists projection) ready
    exact ⟨l,taken,rfl,by simp only [pick,C.Views.Program.decideBranch]⟩
  case preheader ready =>
    obtain ⟨l,pick,taken⟩ := preheader typed cur ready
    refine ⟨l,taken,?_,by simp only [pick,C.Views.Program.decideBranch]⟩
    intro r same yes
    cases same
    exact Renderer.Views.Ordinal.admitted typed cur ready r.separate (yes ▸ pick) r.parsed
  case capacity ready spec =>
    obtain ⟨_,raw,_⟩ := activeStep (m:=m) (op:=.cmp _ _ _) rfl typed (dispatch im typed) cur.typed site
    obtain ⟨_,a,rest⟩ := Result.bind_ok raw
    obtain ⟨_,b,_⟩ := Result.bind_ok rest
    obtain ⟨_,a'⟩ := operandExists projection a
    obtain ⟨_,b'⟩ := operandExists projection b
    obtain ⟨n,count⟩ := estimateArguments cur.storage ready a' b'
    obtain ⟨l,pick,edge,extra⟩ := capacity cur spec b count
    exact ⟨l,edge,extra,by simp only [pick,C.Views.Program.decideBranch]⟩

end ViveProofs.Renderer.Views.Group
