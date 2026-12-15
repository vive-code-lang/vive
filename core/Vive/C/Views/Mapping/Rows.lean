-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Route

/-! Match the whole-element transfers and each control edge in the
    scalar fallback. A value check on the store can refuse a lap. -/
namespace Vive.C.Views.Mapping
open Scalar (Expr Place)
open Counted (operand constant)

private def nextCursor (pos : String) (width : Nat) (next : String) : Block :=
  .assign (.name pos) (.binary .add (operand (.name pos)) (constant width.toUInt64)) next

def load (p : Plan) (r : Route) : Block :=
  let source : Transfer.Operands := ⟨.name p.guard_.source,operand (.name p.guard_.read),.load r.sample⟩
  if p.source = .u8 then .byte none ⟨source,⟨.omitted,false⟩,r.label 2,none⟩
  else .packed ⟨source,p.source,0,0,none,r.label 2⟩

def store (p : Plan) (r : Route) : Block :=
  let target : Transfer.Operands := ⟨.name p.guard_.target,operand (.name p.guard_.written),.store (operand r.sample)⟩
  let next := r.label (p.call+2)
  if p.target = .u8 then
    let guard_ := if r.checked then target.fits else none
    .byte guard_ ⟨target,⟨.omitted,r.checked⟩,next,guard_.map (fun _ => r.site.no)⟩
  else
    let refusal := (r.bound p).map fun n => (Expr.binary .gt (.load (.temp 1)) (constant n),r.site.no)
    .packed ⟨target,p.target,0,0,refusal,next⟩

def initial (w : Worker) (r : Route) (p : Plan) :=
  w.fetch p.fallback = some (.branch (.binary .lt (operand (.name p.guard_.read)) (operand (.name p.guard_.size))) (r.label 1) p.exit) ∧
  w.fetch (r.label 1) = some (load p r) ∧
  w.fetch (r.label 2) = some (nextCursor p.guard_.read p.source.bytes (r.label 3))
instance : Decidable (initial w r p) := by unfold initial; infer_instance

def capture (w : Worker) (r : Route) (p : Plan) : Prop :=
  match p.binding.captured with
  | none => True
  | some (tmp,from_) => word? w.vars (.name tmp) = some (w.params.length+4) ∧
    word? w.vars (.name from_) = some (p.guard_.dst+1) ∧ w.params.length+4 < w.vars.length ∧ p.guard_.dst+3 ≤ w.params.length ∧
    w.fetch (r.label 3) = some (.assign (.name tmp) (operand (.name from_)) (r.label p.call))
instance : Decidable (capture w r p) := by unfold capture; split <;> infer_instance

def invoke (w : Worker) (r : Route) (p : Plan) :=
  w.fetch (r.label p.call) = some (.call r.site) ∧
  r.site = {p.binding.site with yes := r.label (p.call+1)} ∧ r.site.preflight = none
instance : Decidable (invoke w r p) := by unfold invoke; infer_instance

def writes (w : Worker) (r : Route) (p : Plan) :=
  w.fetch (r.label (p.call+1)) = some (store p r) ∧
  w.fetch (r.label (p.call+2)) = some (nextCursor p.guard_.written p.target.bytes (r.label (p.call+3)))
instance : Decidable (writes w r p) := by unfold writes; infer_instance

def publication (w : Worker) (r : Route) (p : Plan) :=
  w.fetch (r.label (p.call+3)) = some (.jump p.fallback) ∧
  w.fetch p.exit = some (.assign r.result (operand (.name p.guard_.written)) (r.label (p.call+5))) ∧
  w.fetch (r.label (p.call+5)) = some (.ret true) ∧ w.fetch p.binding.site.no = some (.ret false)
instance : Decidable (publication w r p) := by unfold publication; infer_instance

end Vive.C.Views.Mapping
