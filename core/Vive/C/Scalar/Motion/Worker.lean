-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Profiles.Points
import Vive.C.Scalar.Motion.Layout

/-! A worker correspondence preserves its public declarations and
    the meaning of every control point. Extra automatic objects have
    word type and are private to the hot implementation. -/
namespace Vive.C.Scalar.Motion
open Scoped (frame)

abbrev Input (w : Worker) (i : Nat) :=
  (w.params[i]?).map (fun v => (v.ty,v.pointer)) = some (.u64,false)

abbrev Private (h c : Worker) (i : Nat) :=
  (h.vars[i]?).map Variable.ty = some .u64 ∧ (frame h c).visible i = false

abbrev Initial (p : Plan) (h c : Worker) :=
  (∀ key ∈ p.keys, Private h c (h.address key)) ∧ (p.need h.entry).saved = [] ∧
    ∀ key ∈ (p.need h.entry).inputs, Input h (h.address key)

abbrev Matched (h c : Worker) (p : Plan) (pc : String) (src : Block) :=
  ∃ dst, c.fetch (p.label pc) = some dst ∧ Point p (frame h c) h pc dst src

structure Pair (hot cold : Worker) where
  plan : Plan
  named : hot.name = cold.name
  extends_ : Scoped.Extends hot cold
  helpers : hot.helpers ⊆ cold.helpers
  entry : plan.label hot.entry = cold.entry
  initial : Initial plan hot cold
  checked : ∀ pc src, hot.fetch pc = some src → Matched hot cold plan pc src
  absent : ∀ pc, hot.fetch pc = none → cold.fetch (plan.label pc) = none

private theorem emptyExpand (e : Expr) : Need.expand {} e = e := by
  unfold Need.expand
  split <;> rfl

private theorem emptyBody (f : Fragment) : Need.body {} f = f := by
  unfold Need.body
  split <;> simp [emptyExpand]

private theorem emptyBlock (b : Block) : Need.block {} b = b := by
  cases b <;> simp [Need.block,emptyBody]

def plain (w : Worker) : Pair w w :=
  { plan := ⟨[],fun _ => {},id⟩
    named := rfl
    extends_ := ⟨rfl,by simp⟩
    helpers := fun _ v => v
    entry := rfl
    initial := by simp [Initial]
    checked := fun _ b hit => by
      refine ⟨b,hit,.usual ?_⟩
      simp [Align,emptyBlock,Scoped.identity,Plan.keeps,Need.covers,Need.cells]
    absent := fun _ h => h }

def validate (hot cold : Worker) : Except String (Pair hot cold) := do
  if e : hot = cold then return e ▸ plain hot
  let p := propose hot cold
  if h : hot.name = cold.name ∧ Scoped.Extends hot cold ∧ hot.helpers ⊆ cold.helpers ∧
      p.label hot.entry = cold.entry ∧ Initial p hot cold ∧ cold.fetch "" = none then
    let ⟨named,vars,helpers,entry,start,unknown⟩ := h
    let present ← Profiles.points hot cold p.label "unproved motion block"
      (fun pc src dst => checkPoint p (frame hot cold) hot pc dst src)
    have absent : ∀ pc, hot.fetch pc = none → cold.fetch (p.label pc) = none := by
      intro l hit
      simpa only [p,propose,coordinate,hit] using unknown
    return ⟨p,named,vars,helpers,entry,start,present.down,absent⟩
  throw s!"{hot.name}: incompatible motion frame or unproved initial operand"

end Vive.C.Scalar.Motion
