-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Transfer.Request

/-! Shrinking one ring into another. A floor in the upper half of the
    backing leaves the original head, sequence and memory unchanged. -/
namespace Vive.Core.Reference.Library.WordDeque.Transfer.Shrink
open Vive.Core Reference Library WordDeque
variable (r : Request Value)

def target := max r.deq.len r.a.toNat
abbrev active := r.deq.cap ≠ 0 ∧ target r ≤ r.deq.cap / 2
def init : Init.Request := ⟨(target r).toUInt64,r.policy,r.mem⟩
def ring (d : Ring) : Ring Value := ⟨d.cap,0,r.deq.items⟩

structure Outcome where
  ok : Bool
  deq : Ring Value
  mem : Memory

def result : Outcome :=
  if active r then
    let m := (init r).final
    match (init r).result with
    | none => ⟨false,r.deq,m⟩
    | some d => ⟨true,ring r d,{m with held:=m.held-r.deq.cap}⟩
  else ⟨true,r.deq,r.mem⟩
def args : Slots := #[some r.deq.owner,word r.a]
def spec : Adapter.Call :=
  let x := result r
  ⟨args r,r.mem,r.policy,r.deq.len,x.ok,#[some x.deq.owner,word r.a],x.mem⟩
def fitSpec : Adapter.Call :=
  let x := result {r with a:=0}
  ⟨#[some r.deq.owner],r.mem,r.policy,r.deq.len,x.ok,#[some x.deq.owner],x.mem⟩

theorem representable : target r < 2^64 := by
  have := r.valid.length
  have := r.a.toNat_lt
  unfold target
  omega
theorem requested : (init r).capacity.toNat = target r :=
  UInt64.toNat_ofNat_of_lt' (representable r)

theorem narrower (yes : active r) (h : (init r).result=some d) :
    target r ≤ d.cap ∧ d.cap < r.deq.cap := by
  obtain ⟨_,_,low,legal,least⟩ := Init.Request.success h
  rw [requested] at low least
  refine ⟨low,?_⟩
  rcases yes with ⟨nz,half⟩
  by_cases z : target r = 0
  · have := least 0 (.inl rfl) (by omega)
    omega
  rcases legal with e | ⟨i,small,e⟩
  · omega
  cases i with
  | zero => simp only [Nat.pow_zero] at e; omega
  | succ i =>
    rw [Nat.pow_succ] at e
    by_cases prev : target r ≤ 2^i
    · have := least (2^i) (.inr ⟨i,by omega,rfl⟩) prev
      omega
    · omega

theorem preserves : (result r).deq.Valid ∧ (result r).deq.items=r.deq.items ∧
    (result r).deq.cap ≤ r.deq.cap := by
  by_cases yes : active r
  · cases h : (init r).result with
    | none =>
      rw [result,if_pos yes,h]
      exact ⟨r.valid,rfl,Nat.le_refl _⟩
    | some d =>
      obtain ⟨low,lt⟩ := narrower r yes h
      have head : headed d.cap 0 := by unfold headed;omega
      have valid : (ring r d).Valid :=
        ⟨Nat.le_trans (Nat.le_of_lt lt) r.valid.fits,head,Nat.le_trans (Nat.le_max_left ..) low⟩
      rw [result,if_pos yes,h]
      exact ⟨valid,rfl,(Nat.le_of_lt lt)⟩
  · rw [result,if_neg yes]
    exact ⟨r.valid,rfl,Nat.le_refl _⟩

/-- Only the allocation attempt is charged when a shrink refuses. -/
theorem refused (bad : (result r).ok = false) :
    (result r).deq = r.deq ∧ (result r).mem = {r.mem with attempts:=r.mem.attempts+1} := by
  by_cases yes : active r
  case neg => simp [result,yes] at bad
  cases h : (init r).result with
  | some d => simp only [result,if_pos yes,h,Bool.true_eq_false] at bad
  | none =>
    rw [result,if_pos yes,h]
    refine ⟨rfl,?_⟩
    change (init r).final=_
    unfold Init.Request.result at h
    unfold Init.Request.final
    cases eq : (init r).width with
    | none =>
      have overflow := (Init.overflow _).mp eq
      rw [requested] at overflow
      have := r.valid.fits
      have := yes.2
      omega
    | some cap =>
      rw [eq,Init.Request.make] at h
      change (Reference.request r.policy r.mem cap).2=_
      change (if (Reference.request r.policy r.mem cap).1 then some (Ring.empty cap) else none)=none at h
      have denied : (Reference.request r.policy r.mem cap).1=false := by
        cases e : (Reference.request r.policy r.mem cap).1
        · rfl
        · simp [e] at h
      unfold Reference.request at denied ⊢
      by_cases z : cap=0
      · simp [z] at denied
      · simp only [beq_iff_eq,z,if_false] at denied ⊢
        rw [denied]; rfl

variable (h : (init r).result=some d)

def app : Append := ⟨⟨Split.fresh d, by
    have valid := (Init.Request.success h).2.1
    exact ⟨valid.fits,valid.head,Nat.zero_le _⟩,
    0,0,r.policy,(init r).final⟩,r.deq,r.valid⟩
def old : Request Value :=
  ⟨{r.deq with items:=[]},⟨r.valid.fits,r.valid.head,Nat.zero_le _⟩,0,0,r.policy,(init r).final⟩

include h in
theorem fresh_owner : (Split.fresh d).owner=d.owner := by
  have nil_ : d.items=[] := congrArg Ring.items (Init.Request.success h).1
  simp [Split.fresh,Ring.owner,Ring.image,Ring.len,Image.storage,Image.cells,nil_]

theorem enough : (app r h).space=Reserve.stay (app r h).need true := by
  unfold Append.space Reserve.result
  have cap := (Init.Request.success h).2.2.1
  rw [requested] at cap
  have room : Reserve.need (app r h).need ≤ (app r h).need.deq.cap := by
    change 0+r.deq.len.toUInt64.toNat ≤ d.cap
    rw [Nat.zero_add,UInt64.toNat_ofNat_of_lt' r.valid.length]
    exact Nat.le_trans (Nat.le_max_left ..) cap
  rw [if_pos room]

theorem joined : (app r h).combined=ring r d := by
  unfold Append.combined
  rw [enough]
  have head : d.head=0 := congrArg Ring.head (Init.Request.success h).1
  change Ring.mk d.cap d.head ([]++r.deq.items) = _
  rw [head,List.nil_append]
  rfl

end Vive.Core.Reference.Library.WordDeque.Transfer.Shrink
