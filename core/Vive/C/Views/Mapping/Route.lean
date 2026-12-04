-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Copy.Route
import Vive.C.Views.Mapping.Syntax

/-! The scalar traversal loads each byte, places it in its lane,
    combines it with the preceding lanes and advances the cursor.
    Output lanes extract a shifted octet and advance the other
    cursor. Verify every physical label of these two sequences. -/
namespace Vive.C.Views.Mapping
open Scalar (Expr Place)
open Counted (operand constant bump)

def Plan.base (p : Plan) : Copy.Plan := let g := p.guard_
  ⟨g.minimum.toUInt64,g.size,g.read,g.written,g.source,g.target,p.exit,p.fallback⟩

inductive Limit where
  | noRow | omitted | checked (size : UInt64)
  deriving DecidableEq, Repr

def Limit.steps : Limit → Nat | .noRow => 0 | _ => 1
def Limit.bound : Limit → Option UInt64 | .checked b => some b | _ => none

structure Route where
  spec : Copy.Route
  limit : Limit
  deriving Repr, DecidableEq

abbrev Route.label (r : Route) := r.spec.label
abbrev Route.temp (r : Route) := r.spec.scratch.element
abbrev Route.sample (r : Route) := r.spec.scratch.sample

def Plan.extra (p : Plan) := if p.binding.captured.isSome then 1 else 0
def readLane (i : Nat) := 2 + 4*i
def Plan.call (p : Plan) := readLane p.source.bytes + p.extra
def Route.writeLane (r : Route) (p : Plan) (i : Nat) := p.call + 1 + r.limit.steps + 4*i

def shift (arg : Place) (k : Nat) (left : Bool) : Expr :=
  if k=0 then operand arg else
  .binary (if left then .shl else .shr) (operand arg) (.binary .band (constant k.toUInt64) (.literal .int 63))

def load (p : Plan) (tmp : Place) (yes : String) : Block :=
  .byte none ⟨⟨.name p.guard_.source,operand (.name p.guard_.read),.load tmp⟩,⟨.omitted,false⟩,yes,none⟩

def store (p : Plan) (tmp : Place) (yes : String) : Block :=
  .byte none ⟨⟨.name p.guard_.target,operand (.name p.guard_.written),.store (operand tmp)⟩,⟨.omitted,false⟩,yes,none⟩

def combine (r : Route) (k : Nat) := if k=0 then operand r.temp else .binary .xor (operand r.sample) (operand r.temp)

def reads (w : Worker) (r : Route) (p : Plan) (i : Nat) :=
  let l := readLane i
  let pos := Place.name p.guard_.read
  w.fetch (r.label l) = some (load p r.temp (r.label (l+1))) ∧
  w.fetch (r.label (l+1)) = some (.assign r.temp (shift r.temp (p.source.shiftAt i) true) (r.label (l+2))) ∧
  w.fetch (r.label (l+2)) = some (.assign r.sample (combine r i) (r.label (l+3))) ∧
  w.fetch (r.label (l+3)) = some (.assign pos (bump pos) (r.label (readLane (i+1))))
instance : Decidable (reads w r p i) := by unfold reads; infer_instance

def shiftedMask (r : Route) (k : Nat) := Copy.octet (if k=0 then r.sample else r.temp)

def writes (w : Worker) (r : Route) (p : Plan) (i : Nat) :=
  let l := r.writeLane p i
  let pos := Place.name p.guard_.written
  let k := p.target.shiftAt i
  w.fetch (r.label l) = some (.assign r.temp (shift r.sample k false) (r.label (l+1))) ∧
  w.fetch (r.label (l+1)) = some (.assign r.temp (shiftedMask r k) (r.label (l+2))) ∧
  w.fetch (r.label (l+2)) = some (store p r.temp (r.label (l+3))) ∧
  w.fetch (r.label (l+3)) = some (.assign pos (bump pos) (r.label (r.writeLane p (i+1))))
instance : Decidable (writes w r p i) := by unfold writes; infer_instance

def initial (w : Worker) (r : Route) (p : Plan) :=
  w.fetch p.fallback = some (.branch (.binary .lt (operand (.name p.guard_.read)) (operand (.name p.guard_.size))) (r.label 1) p.exit) ∧
  w.fetch (r.label 1) = some (.assign r.sample (constant 0) (r.label 2))
instance : Decidable (initial w r p) := by unfold initial; infer_instance

def capture (w : Worker) (r : Route) (p : Plan) : Prop :=
  match p.binding.captured with
  | none => True
  | some (tmp,from_) => word? w.vars (.name tmp) = some (w.params.length+8) ∧
    word? w.vars (.name from_) = some 2 ∧ w.params.length+8 < w.vars.length ∧ 4 ≤ w.params.length ∧
    w.fetch (r.label (readLane p.source.bytes)) = some (.assign (.name tmp) (operand (.name from_)) (r.label p.call))
instance : Decidable (capture w r p) := by unfold capture; split <;> infer_instance

def invoke (w : Worker) (r : Route) (p : Plan) :=
  w.fetch (r.label p.call) = some (.call r.spec.site) ∧
  r.spec.site = {p.binding.site with yes := r.label (p.call+1)} ∧ r.spec.site.preflight = none
instance : Decidable (invoke w r p) := by unfold invoke; infer_instance

def limit (w : Worker) (r : Route) (p : Plan) : Prop :=
  let found := w.fetch (r.label (p.call+1))
  let yes := r.label (r.writeLane p 0)
  match r.limit with
  | .checked n => found = some (.branch (.binary .le (operand r.sample) (constant n)) yes p.binding.site.no)
  | .omitted => found = some (.jump yes)
  | .noRow => True
instance : Decidable (limit w r p) := by unfold limit; split <;> infer_instance

def publication (w : Worker) (r : Route) (p : Plan) :=
  let last := r.writeLane p p.target.bytes
  w.fetch (r.label last) = some (.jump p.fallback) ∧
  w.fetch p.exit = some (.assign r.spec.result (operand (.name p.guard_.written)) (r.label (last+2))) ∧
  w.fetch (r.label (last+2)) = some (.ret true) ∧ w.fetch p.binding.site.no = some (.ret false)
instance : Decidable (publication w r p) := by unfold publication; infer_instance

private def getLimit (p : Plan) : Option Block → Limit
  | some (.branch ..) => .checked p.target.maxValue
  | some (.jump _) => .omitted
  | _ => .noRow

def propose (p : Plan) (w : Worker) : Option Route := do
  let first ← (p.fallback.drop 1).toNat?
  let .call site ← w.fetch (C.label (first+p.call)) | none
  let .assign result _ _ ← w.fetch p.exit | none
  let scratch ← Copy.scratch? p.base w
  let r : Copy.Route := ⟨first,scratch,site,result⟩
  return ⟨r,getLimit p (w.fetch (r.label (p.call+1)))⟩

end Vive.C.Views.Mapping
