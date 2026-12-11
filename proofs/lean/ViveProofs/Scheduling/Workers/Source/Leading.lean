-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Rewrite.Tree
import ViveProofs.Scheduling.Scope.Admission

/-! The launch prefix and its optional foreground binding are determined
    before name resolution. Only annotations and call heads can be
    relabeled when the linker translates them. -/
namespace ViveProofs.Scheduling.Workers.Source
open Vive.Surface
open Vive.Surface.Concurrency (Worker awaits foreground?)
open ViveProofs.Surface.Rewrite
open ViveProofs.Scheduling.Scope

structure WorkerPair (p : Policy) (raw checked : Worker) : Prop where
  name : raw.name = checked.name
  annotation : Optional p.annotation raw.annotation checked.annotation
  call : Expression p raw.call checked.call

theorem independent (h : Expression p x y) : Independent x ↔ Independent y := by
  induction x using Independent.induct generalizing y with
  | case1 => cases h; simp [Independent]
  | case2 _ _ ih => cases h with | unary e => simpa [Independent] using ih e
  | case3 _ _ ih => cases h with | field e _ => simpa [Independent] using ih e
  | case4 _ _ ih => cases h with | propagate e => simpa [Independent] using ih e
  | case5 _ _ _ ia ib =>
    cases h with | binary a b => simpa [Independent] using and_congr (ia a) (ib b)
  | case6 _ _ _ ia ib =>
    cases h with | index a b => simpa [Independent] using and_congr (ia a) (ib b)
  | case7 _ _ _ _ ia ib ic =>
    cases h with | window a b c => simpa [Independent] using and_congr (and_congr (ia a) (ib b)) (ic c)
  | case8 _ _ ih =>
    cases h with
    | call _ n args =>
      simp only [Independent]
      apply Paired.forall_iff
      exact ⟨n,fun i a b => ih _ (Array.getElem_mem a) (args i a b)⟩
  | case9 _ _ _ ie ih =>
    cases h with
    | matchValue e n arms =>
      simp only [Independent]
      refine and_congr (ie e) (Paired.forall_iff ⟨n,?_⟩)
      intro i a b
      apply ih _ (Array.getElem_mem a)
      have project {x y} (pair : ValueArm p x y) : Expression p x.2.2.2 y.2.2.2 := by
        cases pair; assumption
      exact project (arms i a b)
  | case10 _ _ _ _ _ _ _ nw _ _ =>
    cases h <;> try exact (nw _ _ _ _ rfl).elim
    all_goals simp_all [Independent]

private theorem any_await (pair : Paired (Expression p) xs ys) : xs.any awaits = ys.any awaits := by
  have both : (xs.any awaits = false) ↔ (ys.any awaits = false) := by
    rw [Array.any_eq_false',Array.any_eq_false']
    simp only [Bool.not_eq_true,←independent_iff]
    exact Paired.forall_iff (pair.adapt (fun _ _ _ xy => independent xy))
  cases a : xs.any awaits <;> cases b : ys.any awaits <;> simp_all

theorem foreground (pair : Statement p x y) : Optional (WorkerPair p) (foreground? x) (foreground? y) := by
  cases pair <;> try trivial
  case bind ann val =>
    cases val <;> try trivial
    case call head size args =>
      simp only [foreground?,any_await ⟨size,args⟩]
      split
      · trivial
      · exact ⟨rfl,ann,.call head size args⟩

private theorem starts (pair : Statement p x y) : Starts x ↔ Starts y := by
  cases pair <;> try rfl
  case bind ann val =>
    rename_i left right a b name
    cases left <;> cases right <;> try contradiction
    all_goals cases val <;> try rfl
    case none.none.propagate arg => cases arg <;> rfl

private theorem launched (pair : Statement p x y) (launch : Launch g y w) :
    ∃ raw, Launch g x raw ∧ WorkerPair p raw w := by
  cases launch with
  | bind eq =>
    cases pair with
    | bind ann val =>
      have absent {x} (h : Optional p.annotation x none) : x = none := by cases x <;> simp_all [Optional]
      cases absent ann
      cases val with
      | propagate arg =>
        cases arg with
        | spawn n body =>
          obtain ⟨s,rfl,ret⟩ := Paired.single ⟨n,body⟩
          cases ret with
          | ret value => exact ⟨_,.bind eq,rfl,True.intro,value⟩

private theorem prefix_list (h : Leading g ys ws) (pair : Ordered (Statement p) xs ys) :
    ∃ vs, Leading g xs vs ∧ Ordered (WorkerPair p) vs ws := by
  induction h generalizing xs with
  | nil =>
    have : xs = [] := by simpa using pair.1
    cases this
    exact ⟨[],.nil,by simp [Ordered]⟩
  | stop ordinary =>
    cases xs with
    | nil => cases pair.1
    | cons x xs =>
      obtain ⟨first,_⟩ := Ordered.cons.mp pair
      exact ⟨[],.stop (ordinary ∘ (starts first).mp),by simp [Ordered]⟩
  | more child _ ih =>
    cases xs with
    | nil => cases pair.1
    | cons x xs =>
      obtain ⟨first,rest⟩ := Ordered.cons.mp pair
      obtain ⟨v,launch,worker⟩ := launched first child
      obtain ⟨vs,leading,after⟩ := ih rest
      exact ⟨_,.more launch leading,Ordered.cons.mpr ⟨worker,after⟩⟩

theorem children (pair : Block p xs ys) (h : Leading g ys.toList ws.toList) :
    ∃ vs : Array Worker, Leading g xs.toList vs.toList ∧ Paired (WorkerPair p) vs ws := by
  obtain ⟨vs,leading,ws⟩ := prefix_list h pair.lists
  exact ⟨vs.toArray,leading,by simpa using ws.arrays⟩

theorem follows (pair : Block p xs ys) {i : Nat} (h : Follows ys[i]? after) :
    ∃ before, Follows xs[i]? before ∧ Optional (WorkerPair p) before after := by
  refine ⟨_,follows_iff.mpr rfl,?_⟩
  rw [←follows_iff.mp h]
  by_cases a : i < xs.size
  · have b := pair.1 ▸ a
    rw [Array.getElem?_eq_getElem a,Array.getElem?_eq_getElem b]
    exact foreground (pair.2 i a b)
  · have b : ¬ i < ys.size := by rwa [←pair.1]
    rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by omega)]
    trivial

end ViveProofs.Scheduling.Workers.Source
