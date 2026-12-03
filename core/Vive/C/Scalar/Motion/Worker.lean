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
  ∃ dst, c.fetch (p.label pc) = some dst ∧ Point p h c pc dst src

structure Pair (hot cold : Worker) (offer : Providers := unavailable) where
  plan : Plan
  providers : plan.offer = offer
  named : hot.name = cold.name
  extends_ : Scoped.Extends hot cold
  helpers : hot.helpers ⊆ cold.helpers
  entry : plan.label hot.entry = cold.entry
  initial : Initial plan hot cold
  first : plan.possible hot.entry
  firstTime : plan.time hot.entry = none
  checked : ∀ pc src, hot.fetch pc = some src → Matched hot cold plan pc src
  absent : ∀ pc, hot.fetch pc = none → cold.fetch (plan.label pc) = none

private theorem emptyExpand (e : Expr) : Need.expand {} want e = e := by
  unfold Need.expand
  split
  · rfl
  split <;> rfl

private theorem emptyBody (f : Fragment) : Need.body {} want f = f := by
  unfold Need.body
  split <;> simp [emptyExpand]

private theorem emptyCheck (f : Fragment) : Need.checked {} b f = f := by
  have no (e : Expr) : Need.knows {} e = false := by unfold Need.knows; cases Fixed.claim e <;> rfl
  unfold Need.checked
  split <;> simp [no]

private theorem emptyBlock (b : Block) : Need.block {} dst b = b := by
  cases b <;> simp [Need.block,emptyBody]

def plain (w : Worker) (offer : Providers := unavailable) : Pair w w offer :=
  { plan := {offer,keys:=[],need:=fun _ => {},label:=id}
    providers := rfl
    named := rfl
    extends_ := ⟨rfl,by simp⟩
    helpers := fun _ v => v
    entry := rfl
    initial := by simp [Initial]
    first := rfl
    firstTime := rfl
    checked := fun _ b hit => by
      refine ⟨b,hit,.usual ?_⟩
      cases b <;> simp [Align,Plan.current,Ordered.restoreTest,emptyCheck,emptyBlock,Scoped.identity,Plan.keeps,Retains,Plan.allowed,Plan.carries,Ordered.Carries,Ordered.Keeps]
    absent := fun _ h => h }

private def inspectPlan (p : Plan) (hot cold : Worker) (offer : Providers)
    (supplied : p.offer = offer) (place : p.label = coordinate hot cold) : Except String (Pair hot cold offer) := do
  if h : hot.name = cold.name ∧ Scoped.Extends hot cold ∧ hot.helpers ⊆ cold.helpers ∧
      p.label hot.entry = cold.entry ∧ Initial p hot cold ∧ p.possible hot.entry ∧ p.time hot.entry = none ∧ cold.fetch "" = none then
    let ⟨named,vars,helpers,entry,start,ok,first,unknown⟩ := h
    let present ← Profiles.points hot cold p.label "unproved motion block"
      (fun pc src dst => checkPoint p hot cold pc dst src)
    have absent : ∀ pc, hot.fetch pc = none → cold.fetch (p.label pc) = none := by
      intro l hit
      simpa only [place,coordinate,hit] using unknown
    return ⟨p,supplied,named,vars,helpers,entry,start,ok,first,present.down,absent⟩
  throw s!"{hot.name}: incompatible motion frame or unproved initial operand"

def validate (hot cold : Worker) (offer : Providers := unavailable) : Except String (Pair hot cold offer) := do
  if e : hot = cold then return e ▸ plain hot offer
  let p := propose hot cold offer
  match inspectPlan p hot cold offer rfl rfl with
  | .ok ok => return ok
  | .error _ => inspectPlan (p.enrich hot) hot cold offer rfl rfl

end Vive.C.Scalar.Motion
