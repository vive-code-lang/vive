-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Boundary
import Vive.C.Scalar.Motion.Providers
import Vive.C.Scalar.Motion.Known
import Vive.C.Scalar.Effects.Writes

/-! A profile correspondence proposes the source coordinate,
    available words and counted-loop phase for each physical label.
    Every proposal is validated against the parsed statements. -/
namespace Vive.C.Scalar.Motion

structure Plan where
  possible : String → Bool := fun _ => true
  offer : Providers := unavailable
  keys : List Place
  need : String → Need
  label : String → String
  time : String → Option Ordered.Mark := fun _ => none
  front : String → Option Ordered.Front := fun _ => none

abbrev Plan.layout (p : Plan) := Control.Layout.mapped p.label
abbrev fragment (acts : List Action) (next : String) := Fragment.mk [] acts next

abbrev Plan.allowed (p : Plan) (pc : String) (b : Block) (next : String) :=
  p.possible next = true ∨ (p.need pc).rejects b next = true

abbrev Plan.exits (p : Plan) (pc : String) (b : Block) :=
  ∀ next ∈ Effects.edges b, p.allowed pc b next

abbrev Plan.carries (p : Plan) (a : Address) (pc : String) (raw : Block) (next : String) :=
  Ordered.Carries a raw next (p.time pc) (p.time next)

abbrev Setup (p : Plan) (a : Address) (pc next : String) (r : Ordered.Front) :=
  Ordered.Permits r p.keys a (p.need pc) ∧ Ordered.BatchSafe r.clock p.keys a (p.need next) r.init ∧
  (p.need pc).covers (p.need r.fallback) ∧ p.time r.fallback = none ∧ p.time next = r.clock.mark .test

abbrev Latch (p : Plan) (a : Address) (pc next : String) (c : Ordered.Clock) (ops : List Action) :=
  Ordered.BatchSafe c p.keys a (p.need next) ops ∧ p.time pc = c.mark .advanced ∧ p.time next = c.mark .test

abbrev Writes (p : Plan) (a : Address) (pc next : String) := Batch p.keys a (p.need next) (p.need pc)

inductive Stage (p : Plan) (a : Address) (pc next : String) : List Action → Prop where
  | ordinary (safe : Writes p a pc next ops) (time : p.carries a pc (.transfer (fragment ops next)) next) :
      Stage p a pc next ops
  | opened (r : Ordered.Front) (safe : Setup p a pc next r) (values : Batch p.keys a (p.need next) ((p.need pc).assume r.guard.before) r.init) :
      Stage p a pc next r.body
  | advance (c : Ordered.Clock) (ops : List Action) (safe : Latch p a pc next c ops) (values : Writes p a pc next ops) :
      Stage p a pc next (ops ++ [c.tick])

def Stage.inspect (p : Plan) (a : Address) (pc next : String) (xs : List Action) : Option (PLift (Stage p a pc next xs)) := do
  let batch := Batch.check p.keys a (p.need next) (p.need pc)
  if let some r := p.front pc then
    if h : r.body = xs ∧ Setup p a pc next r then
      let before := (p.need pc).assume r.guard.before
      if let some ok := Batch.check p.keys a (p.need next) before r.init then return ⟨h.1 ▸ Stage.opened r h.2 ok.down⟩
  if let some ⟨c,.test⟩ := p.time next then
    let ops := xs.dropLast
    if h : ops ++ [c.tick] = xs ∧ Latch p a pc next c ops then
      if let some ok := batch ops then return ⟨h.1 ▸ Stage.advance c ops h.2 ok.down⟩
  if keep : p.carries a pc (.transfer (fragment xs next)) next then
    return ⟨.ordinary (← batch xs).down keep⟩
  none

end Vive.C.Scalar.Motion
