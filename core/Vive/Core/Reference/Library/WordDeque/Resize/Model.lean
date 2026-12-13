-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Image.Gap
import Vive.Core.Reference.Library.WordDeque.Reserve.Reader
import Vive.Core.Reference.Library.WordDeque.Arithmetic
import Vive.Core.Reference.Library.WordDeque.Metrics
import Vive.Core.Reference.Library.Adapter.Flow.Reader

/-! Truncation keeps a prefix. Resizing prepares the capacity in
    a single reserve request, then appends the given item as many
    times as needed. Refusal returns the original ring. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Resize
open Adapter

inductive Kind where | cut | resize
  deriving DecidableEq
def Kind.arity : Kind → Arity | .cut => .one | .resize => .two
def Kind.locals : Kind → Nat | .cut => 7 | .resize => 8
def Kind.pc : Kind → Nat | .cut => 7 | .resize => 9
def Kind.args (k : Kind) (r : Offer α) (v : Ring α) := match k with
  | .cut => #[some v.owner,word r.a]
  | .resize => #[some v.owner,word r.a,some (Resident.value r.item)]

def target (r : Offer α) := r.a.toNat
def excess (r : Offer α) := r.deq.len - target r
def need (r : Offer α) := target r - r.deq.len
def more (r : Offer α) := {r.toRequest with a := (need r).toUInt64}
def reserve (r : Offer α) := Reserve.result (more r) false
def shrunk (r : Offer α) := r.deq.retain (target r)
def settle (v : Ring α) (i : Nat) (m : Memory) :=
  (v.items.drop i).foldl (fun mem x => Reference.release (Resident.value x) mem) m
theorem settled {v : Ring α} (h : v.len ≤ i) : settle v i m = m := by
  rw [settle,List.drop_of_length_le h]; rfl
theorem settle_next {v : Ring α} (h : i < v.len) :
    settle v i m = settle v (i+1) (Reference.release (Resident.value (v.get i)) m) := by
  rw [settle,List.drop_eq_getElem_cons h,List.foldl_cons,Ring.get,getElem?_pos v.items i h]; rfl

def prefixState (r : Offer α) : Reserve.Outcome α := ⟨true,shrunk r,settle r.deq (target r) r.mem⟩
def enlarged (r : Offer α) := {(reserve r).deq with items := r.deq.items ++ List.replicate (need r) r.item}
def Kind.result (k : Kind) (r : Offer α) :=
  if k = .cut ∨ target r ≤ r.deq.len then prefixState r else
    let o := reserve r
    if o.ok then {o with deq := enlarged r} else o
def Kind.work (k : Kind) (r : Offer α) := if k = .cut then excess r else excess r + if (reserve r).ok then need r else 0
def Kind.raw (k : Kind) (r : Offer α) : Call :=
  let o := k.result r
  ⟨k.args r r.deq,r.mem,r.policy,k.work r,o.ok,k.args r o.deq,o.mem⟩

variable {r : Offer α}
theorem needed (r : Offer α) : (more r).a.toNat = need r :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.sub_le ..) r.a.toNat_lt)
theorem before (r : Offer α) : (reserve r).deq.items = r.deq.items := (Reserve.preserves (more r) false).items
theorem enough (h : (reserve r).ok) : r.deq.len + need r ≤ (reserve r).deq.cap := by
  have width := Reserve.reserved h
  change r.deq.len+(more r).a.toNat ≤ (reserve r).deq.cap at width
  rwa [needed] at width
theorem size (r : Offer α) : (enlarged r).len = r.deq.len + need r := by simp [enlarged,Ring.len]
theorem valid (h : (reserve r).ok) : (enlarged r).Valid := by
  have cap := (Reserve.preserves (more r) false).valid
  exact ⟨cap.fits,cap.head,by rw [size]; exact enough h⟩
theorem prior (r : Offer α) : (enlarged r).retain r.deq.len = (reserve r).deq := by
  have eq : (enlarged r).items.take r.deq.len = (reserve r).deq.items := by
    simp [enlarged,Ring.len,before]
  unfold Ring.retain; rw [eq]; rfl
theorem repeated (h : r.deq.len ≤ i) (lt : i < (enlarged r).len) : (enlarged r).get i = r.item := by
  rw [size] at lt
  change r.deq.items.length ≤ i at h
  have left : i-r.deq.items.length < need r := by unfold Ring.len at lt; omega
  simp [Ring.get,enlarged,List.getElem?_append,Nat.not_lt.mpr h,left]

inductive Path where | same | cut | grow (ok : Bool)
  deriving DecidableEq
def classify (r : Offer α) :=
  if target r < r.deq.len then Path.cut else if target r = r.deq.len then .same else .grow (reserve r).ok
def Holds (r : Offer α) : Path → Prop
  | .same => target r = r.deq.len
  | .cut => target r < r.deq.len
  | .grow b => r.deq.len < target r ∧ (reserve r).ok = b

theorem holds (h : classify r = t) : Holds r t := by
  rw [←h]; unfold classify
  split
  · assumption
  · split
    · assumption
    · exact ⟨by omega,rfl⟩

theorem short (k : Kind) (h : target r ≤ r.deq.len) : k.result r = prefixState r := by simp [Kind.result,h]
@[simp] theorem truncate (r : Offer α) : Kind.cut.result r = prefixState r := by simp [Kind.result]
theorem kept (h : r.deq.len ≤ target r) : prefixState r = Reserve.stay r.toRequest true := by
  simp [prefixState,shrunk,Ring.whole h,Reserve.stay,settled h]
theorem accepted (long : r.deq.len < target r) (yes : (reserve r).ok) :
    Kind.resize.result r = ⟨true,enlarged r,(reserve r).mem⟩ := by
  simp [Kind.result,Nat.not_le.mpr long,yes]
theorem refused (long : r.deq.len < target r) (no : (reserve r).ok = false) :
    Kind.resize.result r = ⟨false,r.deq,(reserve r).mem⟩ := by
  have old : (reserve r).deq = r.deq := ((Reserve.preserves (more r) false).refusal no).1
  simp [Kind.result,Nat.not_le.mpr long,no]
  exact (show reserve r = ⟨(reserve r).ok,(reserve r).deq,(reserve r).mem⟩ from rfl).trans (by rw [old,no])

def resized (r : Offer α) := r.deq.items.take (target r) ++ List.replicate (need r) r.item
theorem success (h : (Kind.resize.result r).ok) :
    let o := (Kind.resize.result r).deq
    o.Valid ∧ o.items = resized r ∧ o.len = target r := by
  dsimp only
  by_cases cut : target r ≤ r.deq.len
  · rw [short _ cut]
    refine ⟨r.valid.retain _,?_,?_⟩
    · simp [resized,need,Nat.sub_eq_zero_of_le cut,prefixState,shrunk,Ring.retain]
    · simp [prefixState,shrunk,Nat.min_eq_left cut]
  have long := Nat.lt_of_not_ge cut
  cases k : (reserve r).ok
  · rw [refused long k] at h; contradiction
  · rw [accepted long k]
    refine ⟨valid k,?_,?_⟩
    · unfold resized; rw [List.take_of_length_le (Nat.le_of_lt long)]; rfl
    · rw [size]; unfold need; omega

theorem failure (h : (Kind.resize.result r).ok = false) :
    r.deq.len < target r ∧ (reserve r).ok = false ∧ (Kind.resize.result r).deq = r.deq ∧
      (Kind.resize.result r).mem = (reserve r).mem ∧ (reserve r).mem.held = r.mem.held := by
  by_cases cut : target r ≤ r.deq.len
  · rw [short _ cut] at h; contradiction
  have long := Nat.lt_of_not_ge cut
  cases k : (reserve r).ok
  · rw [refused long k]
    exact ⟨long,rfl,rfl,rfl,((Reserve.preserves (more r) false).refusal k).2⟩
  · rw [accepted long k] at h; contradiction

end Resize

end Vive.Core.Reference.Library.WordDeque
