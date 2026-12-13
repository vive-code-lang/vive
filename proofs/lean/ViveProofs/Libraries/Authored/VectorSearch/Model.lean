-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Slices.Bounds.Query
import ViveProofs.Libraries.Slices.Region

/-! A vector search borrows [lo, hi) and returns the slice's
    position relative to the start of the original vector. -/
namespace ViveProofs.Libraries.Authored.VectorSearch
open Vive.Core Reference Library IndexedSort

structure Query (k : StructuralKeys.Plan) where
  values : Array Value
  sized : values.size < UInt64.size
  capacity : Nat
  first : UInt64
  stop : UInt64
  needle : Value
  ready : k.Ready needle
  keys : ∀ i, first.toNat ≤ i → i < stop.toNat → i < values.size → k.Ready (Resident.contents values i)
  mem : Memory
  policy : RunPolicy

namespace Query
variable (r : Query k)
abbrev lo := r.first.toNat
abbrev hi := r.stop.toNat
def source := Value.reference (.buffer r.capacity r.values)
abbrev valid := r.lo ≤ r.hi ∧ r.hi ≤ r.values.size
def window (h : r.valid) : Slices.View :=
  ⟨r.values,r.lo,r.hi-r.lo,by have := h.1; have := h.2; omega,
    Nat.lt_of_le_of_lt (Nat.sub_le ..) r.stop.toNat_lt⟩
theorem live (h : r.valid) : (r.window h).Valid k := by
  intro i low
  change i < r.hi-r.lo at low
  have high := h.2
  exact r.keys (i+r.lo) (show r.lo ≤ i+r.lo by omega) (show i+r.lo < r.hi by omega) (by omega)
def loan := if h : r.valid then (r.window h).slot else none
theorem opened (body : Body q Slices.Region.code 1) :
    Slices.Publishes p r.policy q r.mem (Slices.Region.args r.source r.lo r.hi) r.loan := by
  have e : Slices.Region.bounds (Slices.View.array r.values r.sized) r.lo r.hi = r.loan := by
    unfold Slices.Region.bounds loan
    by_cases h : r.valid
    · simp only [Slices.View.array,if_pos h,dif_pos h,Slices.View.slot,Slices.View.value,Slices.View.range,window,
        Nat.add_zero,Nat.zero_add]
    · simp only [Slices.View.array,if_neg h,dif_neg h]
  rw [←e]
  exact Slices.Region.sub body (.buffer r.capacity) r.first.toNat_lt r.stop.toNat_lt
end Query

inductive Operation where | bound (side : Slices.Bounds.Side) | binary
namespace Operation
def slot : Operation → Nat | .bound _ => 5 | .binary => 6
def args (op : Operation) (r : Query k) (pos found : Option Value) : Slots :=
  let a := #[some r.source,reg r.lo,reg r.hi,ref r.needle,pos]
  match op with | .bound _ => a | .binary => a.push found
def inner (op : Operation) (v : Slices.View) (x : Value) (pos found : Option Value) : Slots :=
  match op with | .bound _ => Slices.Contains.args v x pos | .binary => Slices.Binary.args v x pos found
def answer (op : Operation) (r : Query k) (h : r.valid) (i : Nat) (b : Bool) :=
  match op with
  | .bound s => Slices.Bounds.Answer s k (r.window h) r.needle i
  | .binary => Slices.Binary.Answer k (r.window h) r.needle i b

theorem absolute {op : Operation} {r : Query k} {h : r.valid} (a : op.answer r h i b) : r.lo ≤ r.lo+i ∧ r.lo+i ≤ r.hi := by
  have limit : i ≤ r.hi-r.lo := by
    cases op with
    | bound _ => exact a.limit
    | binary => exact a.bound.limit
  have := h.1
  omega

def post (op : Operation) (r : Query k) : Post := fun ok out m =>
  m = r.mem ∧ if h : r.valid then ∃ i b, ok = true ∧
    out = op.args r (reg (r.lo+i)) (word (StructuralKeys.bit b)) ∧ op.answer r h i b
  else ok = false ∧ out = op.args r none none
end Operation

end ViveProofs.Libraries.Authored.VectorSearch
