-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Route
import Vive.Core.Native.ScalarC.Words

/-! The scalar traversal loads each byte, places it in its lane,
    combines it with the preceding lanes and advances the cursor.
    Output lanes extract a shifted octet and advance the other
    cursor. Verify every physical label of these two sequences. -/
namespace Vive.C.Views.Mapping
open Scalar (Expr Place)
open Counted (operand constant bump)

def shift (arg : Place) (k : Nat) (left : Bool) : Expr :=
  if k=0 then operand arg else
  .binary (if left then .shl else .shr) (operand arg) (.binary .band (constant k.toUInt64) (.literal .int 63))

def load (p : Plan) (tmp : Place) (yes : String) : Block :=
  .byte none ⟨⟨.name p.guard_.source,operand (.name p.guard_.read),.load tmp⟩,⟨.omitted,false⟩,yes,none⟩

def store (p : Plan) (tmp : Place) (yes : String) : Block :=
  .byte none ⟨⟨.name p.guard_.target,operand (.name p.guard_.written),.store (operand tmp)⟩,⟨.omitted,false⟩,yes,none⟩

def combine (r : Route) (k : Nat) := if k=0 then operand r.temp else .binary .xor (operand r.sample) (operand r.temp)

def combine32 (r : Route) : Expr :=
  .binary .xor (Core.Native.ScalarC.Workers.small (operand r.sample))
    (Core.Native.ScalarC.Workers.small (operand r.temp))

/-- A big-endian prefix starts with the high byte. A little-endian prefix
    can use a narrow XOR until it reaches the fifth byte. -/
def mergeLane (w : Worker) (r : Route) (p : Plan) (i : Nat) :=
  let step := w.fetch (r.label (readLane i + 2))
  let next := r.label (readLane i + 3)
  step = some (.assign r.sample (combine r i) next) ∨
    ((if p.source.bigEndian then p.source.bytes else i+1) ≤ 4) ∧
    step = some (.assign r.sample (combine32 r) next)
instance : Decidable (mergeLane w r p i) := by unfold mergeLane; infer_instance

def reads (w : Worker) (r : Route) (p : Plan) (i : Nat) :=
  let l := readLane i
  let pos := Place.name p.guard_.read
  w.fetch (r.label l) = some (load p r.temp (r.label (l+1))) ∧
  w.fetch (r.label (l+1)) = some (.assign r.temp (shift r.temp (p.source.shiftAt i) true) (r.label (l+2))) ∧
  mergeLane w r p i ∧
  w.fetch (r.label (l+3)) = some (.assign pos (bump pos) (r.label (readLane (i+1))))
instance : Decidable (reads w r p i) := by unfold reads; infer_instance

def shiftedMask (r : Route) (k : Nat) := Copy.octet (if k=0 then r.sample else r.temp)

def Limit.small (m : Limit) := m.bound.any (·.toNat < 2^32)

def outputShift (w : Worker) (r : Route) (l k : Nat) :=
  let fetch := w.fetch (r.label l)
  let to_ := r.label (l+1)
  fetch = some (.assign r.temp (shift r.sample k false) to_) ∨
    r.limit.small ∧ fetch = some (.assign r.temp (Core.Native.ScalarC.Workers.shift32 (operand r.sample) k.toUInt64) to_)
instance : Decidable (outputShift w r l k) := by unfold outputShift; infer_instance

def sampleRows (w : Worker) (r : Route) (l k : Nat) :=
  outputShift w r l k ∧ w.fetch (r.label (l+1)) = some (.assign r.temp (shiftedMask r k) (r.label (l+2)))
instance : Decidable (sampleRows w r l k) := by unfold sampleRows; infer_instance

def buffered (w : Worker) (r : Route) (l : Nat) :=
  w.fetch (r.label l) = some (.assign r.temp (operand r.temp) (r.label (l+1))) ∧
  w.fetch (r.label (l+1)) = some (.assign r.temp (Copy.octet r.temp) (r.label (l+2)))
instance : Decidable (buffered w r l) := by unfold buffered; infer_instance

def writes (w : Worker) (r : Route) (p : Plan) (i : Nat) (pointer : Bool) :=
  let l := r.writeLane p i
  let pos := Place.name p.guard_.written
  let k := p.target.shiftAt i
  (sampleRows w r l k ∨ pointer = false ∧ i = 0 ∧ k = 0 ∧ p.source.bytes = 1 ∧ buffered w r l) ∧
  w.fetch (r.label (l+2)) = some (store p r.temp (r.label (l+3))) ∧
  w.fetch (r.label (l+3)) = some (.assign pos (bump pos) (r.label (r.writeLane p (i+1))))
instance : Decidable (writes w r p i pointer) := by unfold writes; infer_instance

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

end Vive.C.Views.Mapping
