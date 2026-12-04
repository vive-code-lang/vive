-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Export.Estimate
import ViveProofs.Cost.CallPlan

/-! In a topologically ordered graph the worklist accepts exactly the
    unique assignment of frame costs satisfying the inline budgets. -/
namespace ViveProofs.Cost.Export

open Vive Vive.Source Vive.Surface.Export

/-- Direct costs use the same internal edges as the physical call
    index. Charged calls to external declarations have zero cost. -/
def Aligned (ds : Declarations) (graph : Surface.CallPlan.Calls) (order : List String) :=
  ∀ x ∈ order, ∀ y ∈ order, y ∈ calls (ds.get! x).body.toList → y ∈ CallPlan.children graph x

theorem Aligned.subset (h : Aligned ds g xs) (sub : ys ⊆ xs) : Aligned ds g ys :=
  fun _ x _ y => h _ (sub x) _ (sub y)

private theorem closed (h : CallPlan.Postorder g xs) : ∀ n ∈ xs, CallPlan.children g n ⊆ xs := by
  induction h with
  | empty => simp
  | add old final ih =>
    intro x member y sub
    apply List.mem_append_left
    rcases List.mem_append.mp member with a | b
    · exact ih _ a sub
    cases List.mem_singleton.mp b
    exact final sub

private def Earlier (ds : Declarations) (xs : List String) (n : String) :=
  ∀ x ∈ xs ++ [n], n ∉ calls (ds.get! x).body.toList

private theorem earlier (ok : CallPlan.Postorder g xs) (known : CallPlan.children g n ⊆ xs)
    (h : Aligned ds g (xs ++ [n])) (fresh : n ∉ xs) : Earlier ds xs n := by
  intro x mem use_
  have invoked := h _ mem n (by simp) use_
  apply fresh
  rcases List.mem_append.mp mem with a | b
  · exact closed ok x a invoked
  cases List.mem_singleton.mp b
  exact known invoked

private theorem Earlier.frame {x : String} (h : Earlier ds xs n) (mem : x ∈ xs ++ [n]) (rate : Rates) (v : Estimate) :
    frame ds root (book rate n v) x = frame ds root rate x := by
  apply price_congr
  intro y use_
  have ne : n ≠ y := by intro e; rw [←e] at use_; exact h x mem use_
  simp [book,ne]

/-- Simultaneous slot and instruction equations for the expanded
    frames. Each cost fits the existing compiler bounds. -/
structure Equations (ds : Declarations) (root : String) (xs : List String) (rate : Rates) : Prop where
  zero : ∀ x, x ∉ xs → rate x = {}
  assigns : ∀ x ∈ xs, rate x = frame ds root rate x
  fits : ∀ x ∈ xs, Fits (rate x)

private theorem Equations.more (old : Equations ds root xs rate) (h : Earlier ds xs n) (fits : Fits (frame ds root rate n)) :
    Equations ds root (xs ++ [n]) (charged ds root rate n) := by
  constructor
  · intro x miss
    simp only [List.mem_append,List.mem_singleton,not_or] at miss
    simp [charged,book,Ne.symm miss.2,old.zero x miss.1]
  · intro x hit
    rw [charged,h.frame hit]
    by_cases eq : n = x
    · simp [book,eq]
    have mem := (List.mem_append.mp hit).resolve_right (by simp [Ne.symm eq])
    simpa only [book,if_neg eq] using old.assigns x mem
  intro x hit
  by_cases eq : n = x
  · subst x; simpa [charged,book] using fits
  have mem := (List.mem_append.mp hit).resolve_right (by simp [Ne.symm eq])
  simpa only [charged,book,if_neg eq] using old.fits x mem

private theorem Equations.less (ok : Equations ds root (xs ++ [n]) rate) (h : Earlier ds xs n)
    (fresh : n ∉ xs) : Equations ds root xs (book rate n {}) := by
  constructor
  · intro x miss
    by_cases same : n = x
    · simp [book,same]
    simp only [book,if_neg same]
    exact ok.zero _ (by simp [miss,Ne.symm same])
  · intro x hit
    have earlier_ := List.mem_append_left [n] hit
    have ne : n ≠ x := fun e => fresh (e.symm ▸ hit)
    rw [h.frame earlier_]
    simpa only [book,if_neg ne] using ok.assigns _ earlier_
  intro x hit
  have ne : n ≠ x := fun e => fresh (e.symm ▸ hit)
  simpa only [book,if_neg ne] using ok.fits x (List.mem_append_left _ hit)

private theorem next (ran : Account ds root (xs ++ [n]) rate) :
    ∃ t, Account ds root xs t ∧ Fits (frame ds root t n) ∧ rate = charged ds root t n := by
  generalize h : xs ++ [n] = names at ran
  cases ran with
  | start => simp at h
  | @record ys prev x old fit =>
    have left := congrArg List.dropLast h
    have id_ := congrArg List.getLast? h
    simp at left id_
    cases left; cases id_
    exact ⟨prev,old,fit,rfl⟩

theorem solving (post : CallPlan.Postorder g xs) (aligned : Aligned ds g xs) (once : xs.Nodup) :
    Account ds root xs rate ↔ Equations ds root xs rate := by
  induction post generalizing rate with
  | empty =>
    constructor
    · intro a
      exact ⟨fun _ => a.absent,by simp,by simp⟩
    intro a
    have eq : rate = empty := funext fun n => a.zero n (by simp)
    rw [eq]; exact .start
  | @add ys n post_ deps ih =>
    have dup := List.pairwise_append.mp once
    have fresh : n ∉ ys := fun mem => dup.2.2 _ mem _ List.mem_cons_self rfl
    have no := earlier post_ deps aligned fresh
    have prior := aligned.subset (ys := ys) (fun _ => List.mem_append_left _)
    constructor
    · intro ran
      obtain ⟨_,finished,fit,rfl⟩ := next ran
      exact ((ih prior dup.1).mp finished).more no fit
    intro eq
    let prev := book rate n {}
    have done_ : Account ds root ys prev := (ih prior dup.1).mpr (eq.less no fresh)
    have last : n ∈ ys ++ [n] := by simp
    have back : frame ds root prev n = rate n := (no.frame last rate {}).trans (eq.assigns _ last).symm
    have update : charged ds root prev n = rate := by
      funext x
      unfold charged
      rw [back]
      by_cases same : n = x <;> simp [book,prev,same]
    rw [←update]
    exact .record done_ (by rw [back]; exact eq.fits _ last)

theorem solution_iff {order : Array String} (ok : CallPlan.Postorder g order.toList)
    (align : Aligned ds g order.toList) (unique : order.toList.Nodup) :
    (estimates ds root order).isSome ↔ ∃ rate, Equations ds root order.toList rate := by
  rw [estimates_iff]
  exact exists_congr fun _ => solving ok align unique

theorem Equations.unique {order : Array String} (ok : CallPlan.Postorder g order.toList)
    (align : Aligned ds g order.toList) (unique : order.toList.Nodup)
    (a : Equations ds root order.toList s) (b : Equations ds root order.toList t) : s = t := by
  obtain ⟨u,load,rfl⟩ := ((solving ok align unique).mpr a).readable
  obtain ⟨v,load',rfl⟩ := ((solving ok align unique).mpr b).readable
  exact congrArg read (Option.some.inj (load.symm.trans load'))

/-- The rates charged by each step already include the final rate for
    every physical child, even if the index contains unusual names. -/
theorem Account.prices (account : Account ds root xs rate) (post : CallPlan.Postorder g xs) (once : xs.Nodup) :
    ∀ x ∈ xs, ∃ prior, rate x = frame ds root prior x ∧
      ∀ y ∈ CallPlan.children g x, rate y = prior y := by
  induction post generalizing rate with
  | empty => simp
  | @add ys n order deps ih =>
    obtain ⟨prior,old,_,rfl⟩ := next account
    have dup := List.pairwise_append.mp once
    have keep (x) (hx : x ∈ ys) : charged ds root prior n x = prior x := by
      have ne : n ≠ x := Ne.symm (dup.2.2 x hx n List.mem_cons_self)
      simp [charged,book,ne]
    intro x mem
    rcases List.mem_append.mp mem with early | final_
    · obtain ⟨p,eq,used⟩ := ih old dup.1 x early
      exact ⟨p,(keep x early).trans eq,fun y edge=>(keep y (closed order x early edge)).trans (used y edge)⟩
    cases List.mem_singleton.mp final_
    exact ⟨prior,by simp [charged,book],fun y edge=>keep y (deps edge)⟩

end ViveProofs.Cost.Export
