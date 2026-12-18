-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Loop
import Vive.Core.IR.Integer.Encoding
import ViveProofs.Renderer.Ordered.Trips
import ViveProofs.Renderer.Ordered.Span

/-! Relate a cursor in the generated worker to each admitted lap. -/
namespace ViveProofs.ABI.Mapped.Bodies.Ordered
open Vive Vive.Core
open C.Mapped.Body (Gate Walk Window LoopHelpers)
open Renderer.Ordered
variable {g : Gate} {lo hi count : UInt64} {k : Nat} {w : Walk}

def stride (g : Gate) : Int :=
  match g.window with
  | .capacity _ => 1
  | .stride w => Renderer.Ordered.Trips.stride w.params

def ordinal (g : Gate) (lo : UInt64) (k : Nat) : Int := (lo.toNat : Int) + (k : Int)*stride g
def cursorAt (g : Gate) (lo : UInt64) (k : Nat) := intWord (ordinal g lo k)

private theorem step_mod : (g.delta.toNat : Int) = stride g % 2^64 := by
  cases win : g.window with
  | capacity => simp [Gate.delta,stride,win]
  | stride w =>
    have := w.step.toNat_lt
    simp only [Gate.delta,stride,win,Trips.stride,Walk.params,Runtime.signed]
    split <;> simp [UInt64.toNat_sub,UInt64.size] <;> omega

@[simp] theorem cursor_zero : cursorAt g lo 0 = lo := by
  have := intWord_mod (ordinal g lo 0)
  have := lo.toNat_lt
  apply UInt64.toNat_inj.mp
  simp [cursorAt,ordinal] at *
  omega

theorem cursor_next : cursorAt g lo (k+1) = cursorAt g lo k + g.delta := by
  have next_ : ordinal g lo (k+1) = ordinal g lo k + stride g := by
    simp [ordinal,Int.add_mul,Int.add_assoc]
  simp only [cursorAt,next_]
  have h := intWord_mod (ordinal g lo k)
  have h' := intWord_mod (ordinal g lo k + stride g)
  have d := step_mod (g := g)
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add]
  omega

def Tested (g : Gate) (k : Nat) := k > 0 ∨ !g.postCount
def Visited (g : Gate) (lo hi count : UInt64) :=
  ∀ k ≤ count.toNat, Tested g k → (g.relation.holds (cursorAt g lo k).toNat hi.toNat ↔ k < count.toNat)

private theorem value (h : 0 ≤ ordinal g lo k ∧ ordinal g lo k < 2^64) :
    ((cursorAt g lo k).toNat : Int) = ordinal g lo k := by
  simp only [cursorAt,intWord_mod]
  omega

private theorem distance (lo hi : UInt64) : (Gate.distance lo hi).toNat = hi.toNat-lo.toNat := by
  have := lo.toNat_lt
  have := hi.toNat_lt
  unfold Gate.distance
  split <;> simp [UInt64.lt_iff_toNat_lt,UInt64.toNat_sub,UInt64.size] at * <;> omega

private theorem direct (h : g.window = .capacity scale) : Visited g lo hi (Gate.distance lo hi) := by
  intro k upto _
  have low := lo.toNat_lt
  have high := hi.toNat_lt
  have run := distance lo hi
  have seq : ordinal g lo k = (lo.toNat : Int)+k := by simp [ordinal,stride,h]
  have same := value (g := g) (lo := lo) (k := k) (by omega)
  simp only [Gate.relation,h,IR.WordRelation.holds]
  omega

private def trip (w : Walk) : Loops.Trip :=
  let step := Trips.stride w.params
  ⟨0,0,step,if w.post then step else 0,.lit 0,w.relation,0,0,w.post,.exact⟩

private theorem active (r : IR.WordRelation) (i j : Nat) :
    r.holds i j ↔ Loops.Counting.active r (i:Int) j := by
  cases r <;> simp [IR.WordRelation.holds,Loops.Counting.active] <;> omega

private theorem bounded (end_ : 0 ≤ ordinal g lo n ∧ ordinal g lo n < 2^64) (upto : k ≤ n) :
    0 ≤ ordinal g lo k ∧ ordinal g lo k < 2^64 := by
  have low := lo.toNat_lt
  have le : (k:Int) ≤ n := by omega
  unfold ordinal at *
  by_cases pos : 0 ≤ stride g
  · have := Int.mul_nonneg (show 0 ≤ (k:Int) by omega) pos
    have := Int.mul_le_mul_of_nonneg_right le pos
    omega
  · have neg : stride g ≤ 0 := by omega
    have := Int.mul_le_mul_of_nonpos_right (show (0:Int) ≤ k by omega) neg
    have := Int.mul_le_mul_of_nonpos_right le neg
    omega

private theorem measured (win : g.window = .stride w)
    (got : (trip w).count? lo.toNat hi.toNat = some count.toNat) : Visited g lo hi count := by
  obtain ⟨j,total,holds,stop⟩ := (trip w).count_visits got
  have last := (trip w).last_in_word got total
  let skip := if w.post then 1 else 0
  change count.toNat = j + skip at total
  have same (n : Nat) : ordinal g lo (n+skip) = (lo.toNat:Int)+(trip w).phase+(n:Int)*(trip w).step := by
    cases post : w.post <;> simp [ordinal,stride,win,trip,skip,post,Int.add_mul,Int.add_assoc,Int.add_comm]
  intro k le tested
  have first : skip ≤ k := by
    cases post : w.post <;> simp [skip,Tested,Gate.postCount,win,post] at * <;> omega
  have range : 0 ≤ ordinal g lo count.toNat ∧ ordinal g lo count.toNat < 2^64 := by
    rw [total,same]; exact last
  have read := value (bounded range le)
  let n := k-skip
  have eq : k = n+skip := by omega
  rw [active,read,eq,same]
  simp only [Gate.relation,win]
  change (trip w).testHolds _ _ n ↔ _
  by_cases lt : n < j
  · exact iff_of_true (holds n lt) (by omega)
  · have end_ : n = j := by omega
    simp [end_,stop,total]

theorem count_visits (g : Gate) (lo hi : UInt64) :
    g.count .standard lo hi = some none ∨
    ∃ n, g.count .standard lo hi = some (some n) ∧ Visited g lo hi n := by
  cases win : g.window with
  | capacity => exact .inr ⟨_,by simp [Gate.count,win],direct win⟩
  | stride w =>
    let out := C.Scalar.Ordered.Trips.result lo hi w.params
    have invoke_ : LoopHelpers.standard.count lo hi w = some out := rfl
    cases ok : out.admitted
    · left; simp [Gate.count,win,invoke_,ok]
    have supplied := Trips.result_initialized lo hi w.params
    change out.admitted = false ∨ ∃ k, out.value = some k at supplied
    obtain ⟨k,value_⟩ := supplied.resolve_left (by simp [ok])
    have shape : Trips.Describes w.params (trip w) := by
      refine ⟨?_,rfl,rfl,rfl⟩
      cases post : w.post <;> simp [trip,Trips.stride,Walk.params,post,Runtime.signed]
    have hit : C.Scalar.Ordered.Trips.admitted out = some k.toNat := by
      simp [C.Scalar.Ordered.Trips.admitted,ok,value_]
    exact .inr ⟨k,by simp [Gate.count,win,invoke_,ok,value_],measured win ((Trips.result_iff shape w.nonzero).mp hit)⟩

def Fits (g : Gate) (lo count len : UInt64) :=
  ∀ k < count.toNat, cursorAt g lo k < len / g.scale

private theorem window (win : g.window = .stride w) (ok : (w.span lo count len).accepts) :
    Fits g lo count len := by
  let s : Loops.Span := ⟨0,0,1,.lit 0,1,0,Trips.stride w.params⟩
  have shape : Renderer.Ordered.Span.Describes (w.span lo count len) s := ⟨rfl,rfl,rfl,rfl⟩
  intro k lt
  rcases shape.accepts.mp ok with empty | ⟨_,fit⟩
  · simp [Walk.span] at empty; simp [empty] at lt
  have holds := s.covers fit lt
  have index : s.index lo.toNat k = ordinal g lo k := by
    simp [s,Loops.Span.index,ordinal,stride,win,Int.mul_comm]
  change 0 ≤ s.index lo.toNat k ∧ s.index lo.toNat k + 1 ≤ (len.toNat:Int) at holds
  rw [index] at holds
  have hi := len.toNat_lt
  have p := value (g := g) (lo := lo) (k := k) (by omega)
  simp [Gate.scale,win,UInt64.lt_iff_toNat_lt,UInt64.toNat_div]
  omega

theorem check_covers (visits : Visited g lo hi count) (slot : s i = some (.sequence desc)) :
    g.check .standard s lo hi count i = some false ∨
    g.check .standard s lo hi count i = some true ∧ Fits g lo count desc.count := by
  cases win : g.window with
  | capacity scale =>
    by_cases ok : hi ≤ desc.count / scale
    · refine .inr ⟨by simp [Gate.check,win,slot,ok],?_⟩
      intro k lt
      have below := (visits k (Nat.le_of_lt lt) (by simp [Tested,Gate.postCount,win])).mpr lt
      simp only [Gate.relation,win,IR.WordRelation.holds] at below
      simp only [Gate.scale,win,UInt64.lt_iff_toNat_lt]
      exact Nat.lt_of_lt_of_le below ok
    · left; simp [Gate.check,win,slot,ok]
  | stride w =>
    let a := w.span lo count desc.count
    have call_ : LoopHelpers.standard.span a = some a.accepts := rfl
    cases ok : a.accepts <;> unfold a at ok call_
    · left; simp [Gate.check,slot,win,call_,ok]
    · exact .inr ⟨by simp [Gate.check,slot,win,call_,ok],window win ok⟩

end ViveProofs.ABI.Mapped.Bodies.Ordered
