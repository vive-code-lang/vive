-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Peeling.Plan

/-! A pairing of physical control points after target selection.
    Each block in the hot worker must match its partner in the
    ordinary worker, with one extra ordinary header step at a
    peeled latch. Unresolved labels stay unresolved. -/
namespace Vive.C.Scalar.Peeling

abbrev CheckedPoint (hot cold : Worker) (p : Plan) (pc : String) (src : Block) :=
  ∃ dst, cold.fetch (p.label pc) = some dst ∧ Rule hot cold p pc src dst

structure Pair (hot cold : Worker) where
  plan : Plan
  named : hot.name = cold.name
  params : hot.params = cold.params
  locals : hot.locals = cold.locals
  helpers : hot.helpers ⊆ cold.helpers
  entry : plan.label hot.entry = cold.entry
  fresh : plan.need hot.entry = none
  checked : ∀ pc src, hot.fetch pc = some src → CheckedPoint hot cold plan pc src
  absent : ∀ pc, hot.fetch pc = none → cold.fetch (plan.label pc) = none

def plain (w : Worker) : Pair w w :=
  { plan := ⟨id,fun _ => none⟩
    named := rfl
    params := rfl
    locals := rfl
    helpers := fun _ h => h
    entry := rfl
    fresh := rfl
    checked := fun _ b hit => ⟨b,hit,.same ⟨rfl,by simp [Plan.Keeps]⟩⟩
    absent := fun _ h => h }

private def all (hot cold : Worker) (p : Plan) : (blocks : List (String × Block)) →
    Except String (PLift (∀ x ∈ blocks, CheckedPoint hot cold p x.1 x.2))
  | [] => .ok ⟨by simp⟩
  | (pc,b)::xs => do
    match hit : cold.fetch (p.label pc) with
    | none => throw s!"{hot.name}:{pc}: missing ordinary block"
    | some dst =>
      let some rule := checkRule hot cold p pc b dst | throw s!"{hot.name}:{pc}: unproved copied block"
      let rest ← all hot cold p xs
      return ⟨List.forall_mem_cons.mpr ⟨⟨dst,hit,rule.down⟩,rest.down⟩⟩

def validate (hot cold : Worker) : Except String (Pair hot cold) := do
  if e : hot = cold then return e ▸ plain hot
  let p := propose hot
  if h : hot.name = cold.name ∧ hot.params = cold.params ∧ hot.locals = cold.locals ∧
      hot.helpers ⊆ cold.helpers ∧ p.label hot.entry = cold.entry ∧ p.need hot.entry = none ∧ cold.fetch "" = none then
    let ⟨named,params,locals,helpers,entry,fresh,unknown⟩ := h
    let ok ← all hot cold p hot.blocks
    have present : ∀ pc b, hot.fetch pc = some b → CheckedPoint hot cold p pc b := by
      intro l b hit
      obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
      exact ok.down (l,b) (by simp [eq])
    have absent : ∀ pc, hot.fetch pc = none → cold.fetch (p.label pc) = none := by
      intro l hit
      simpa only [p,propose,names,hit,Option.isSome_none,Bool.false_eq_true,↓reduceIte] using unknown
    return ⟨p,named,params,locals,helpers,entry,fresh,present,absent⟩
  throw s!"{hot.name}: incompatible worker frames"

end Vive.C.Scalar.Peeling
