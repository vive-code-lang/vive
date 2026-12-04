-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Next.Worker
import ViveProofs.Libraries.BTree.Algebra.Create.Worker

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

/-- Actual selected calls, through the first exhaustion response. -/
inductive History (p : Checked) (q : CheckedProc) (pol : RunPolicy) (t : Trees) (m : Memory) :
    State → List Origin → State → Prop where
  | done (exec : Returns p pol fuel (Machine.frame q (Next.args t c none)) m false (Next.args t d none) m) :
      History p q pol t m c [] d
  | more (exec : Returns p pol fuel (Machine.frame q (Next.args t c none)) m true (Next.args t d (some i)) m)
      (next : History p q pol t m d xs out) : History p q pol t m c (i::xs) out

abbrev contains (t : Trees) (xs : List Origin) (k : Value) := ∃ i ∈ xs, tie t.a.order (i.key t) k
abbrev ordered (t : Trees) (xs : List Origin) := List.Pairwise (fun i j => before t.a.order (i.key t) (j.key t)) xs

/-- Extensional set semantics refer to complete original resident keys,
    with membership decided up to their source-declared order. -/
structure Enumeration (t : Trees) (r : Report) (xs : List Origin) : Prop where
  real : ∀ i ∈ xs, i.real t
  covers : ∀ v, r.members v ↔ contains t xs v
  order : ordered t xs
  lower : r.bounds.lo ≤ xs.length
  upper : xs.length ≤ r.bounds.hi

private theorem stop (e : Effect t p q none) : Enumeration t p [] := by
  obtain ⟨missing,count_⟩ := e
  exact ⟨by simp,by simp [missing,contains,nil],.nil,by simp [count_],Nat.zero_le _⟩

private theorem step {v : Origin} (e : Effect t p q (some v)) (tail_ : Enumeration t q xs) : Enumeration t p (v::xs) := by
  obtain ⟨real,partition,bounds⟩ := e
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i top
    rcases List.mem_cons.mp top with rfl|mem
    · exact real
    · exact tail_.real i mem
  · intro k
    rw [partition.partition,tail_.covers]
    simp only [true_and,contains,List.mem_cons]
    constructor
    · rintro (head|⟨i,mem,tie_⟩)
      · exact ⟨v,.inl rfl,head⟩
      · exact ⟨i,.inr mem,tie_⟩
    · rintro ⟨i,rfl|mem,tie_⟩
      · exact .inl tie_
      · exact .inr ⟨i,mem,tie_⟩
  · refine .cons (fun i mem => partition.ahead _ ?_) tail_.order
    exact (tail_.covers _).mpr ⟨i,mem,tie_refl _ _⟩
  · exact Nat.le_trans bounds.lo (Nat.succ_le_succ tail_.lower)
  · exact Nat.le_trans (Nat.succ_le_succ tail_.upper) bounds.hi

theorem ordered.unique {x : Value} (h : ordered t xs) (a : i ∈ xs) (b : j ∈ xs)
    (one : tie t.a.order (i.key t) x) (two : tie t.a.order (j.key t) x) : i=j := by
  induction h with
  | nil => simp at a
  | cons before_ _ ih =>
    rcases List.mem_cons.mp a with heqi|hi
    · subst i
      rcases List.mem_cons.mp b with heqj|hj
      · exact heqj.symm
      · exact ((before_ j hj).2 (t.a.order.trans two.1 one.2)).elim
    · rcases List.mem_cons.mp b with heqj|hj
      · subst j
        exact ((before_ i hi).2 (t.a.order.trans one.1 two.2)).elim
      · exact ih hi hj

theorem ordered.nodup (h : ordered t xs) : xs.Nodup := by
  induction h with
  | nil => exact .nil
  | cons first _ ih =>
    apply List.nodup_cons.mpr
    exact ⟨fun h => (first _ h).2 (t.a.order.refl _),ih⟩

theorem history (t : Trees) (g : Next.Layout p q t.a.projection) (c : State) (ok : Good t c) :
    ∃ xs d, History p q pol t m c xs d ∧ Enumeration t (c.report t) xs ∧ Good t d ∧ c.same d ∧ d.mode=.done := by
  obtain ⟨_,mid,out,ran,valid,same,res,stopped⟩ := Next.worker (m:=m) (pol:=pol) t g ok
  cases out with
  | none => exact ⟨[],mid,.done ran,stop res,valid,same,stopped rfl⟩
  | some i =>
    have decreases : (mid.report t).bounds.hi < (c.report t).bounds.hi := res.2.2.hi
    obtain ⟨xs,d,runs,enum,valid',more,spent⟩ := history t g mid valid
    exact ⟨i::xs,d,.more ran runs,step res enum,valid',⟨same.1.trans more.1,same.2.trans more.2⟩,spent⟩
termination_by (c.report t).bounds.hi

theorem selected (t : Trees) (g : Next.Layout p q t.a.projection) (init : Create.result t k pol m (some c) mem) :
    ∃ xs d, History p q pol t mem c xs d ∧ ordered t xs ∧ xs.Nodup ∧ (∀ i ∈ xs, i.real t) ∧
      (∀ x, combines t k 0 0 x ↔ contains t xs x) ∧ Good t d ∧ c.same d ∧ d.mode=.done := by
  obtain ⟨ok,eq⟩ := Create.denotes init
  obtain ⟨xs,d,runs,enum,rest⟩ := history (pol:=pol) (m:=mem) t g c ok
  exact ⟨xs,d,runs,enum.order,enum.order.nodup,enum.real,by rw [←eq];exact enum.covers,rest⟩

end Algebra

end ViveProofs.Libraries.BTree
