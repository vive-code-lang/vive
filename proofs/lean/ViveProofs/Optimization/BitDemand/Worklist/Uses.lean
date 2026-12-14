-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Worklist.Closure

namespace ViveProofs.Optimization.BitDemand.Worklist
open Vive.Core SSA
open SSA.WordFacts (Context Cache known wordFacts compare?)
open Vive.Core.BitDemand (Mask Demand propagate)

open SSA.WordFacts.Memo (Extends)
open Vive.Core.BitDemand (operandFacts operands)

/-- The masks of trackable SSA definitions. Other operands must be
compared at their entire width. -/
def taken (d : Demand) (v : SSA.Value) := if v.home?.isSome then mask d v else all

def used (d : Demand) (w : Word) := match w with
  | .use v => taken d v
  | _ => all

def received (d : Demand) (b : Binding) := (b.input?.map (taken d)).getD all

@[simp] theorem covers : Includes d (v,m) ↔ Within m (taken d v) := by
  unfold Includes taken
  split <;> simp_all [Within.total]

@[simp] theorem serves_append : Serves d (rs ++ ts) ↔ Serves d rs ∧ Serves d ts := List.forall_mem_append

@[simp] theorem serves_value : Serves d (value w m) ↔ Within m (used d w) := by
  cases w <;> simp [value,Serves,used,Within.total]

@[simp] theorem serves_binding : Serves d (binding b m) ↔ Within m (received d b) := by
  cases b with
  | value _ x => cases x <;> simp [binding,Serves,received,Binding.input?,Within.total]
  | place => simp [binding,Serves,received,Binding.input?,Within.total]

theorem Settled.idle (h : Settled c d s v) (ext : Extends s t) : propagate c v d t = (d,t) := by
  have hold (v m) (ok : Includes d (v,m)) : d.add v m = d := by
    rw [add_eq]
    split
    · rename_i active
      have full := ok active.1
      apply False.elim
      apply active.2
      apply BitDemand.ext
      intro i _
      by_cases hit : bit m i
      · simp [hit,full.at hit]
      · simp [hit]
    · rfl
  have same (rs : List Request) (ok : Serves d rs) : perform d rs = d := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      exact (perform_cons.trans (by rw [hold _ _ (ok r (.head _))])).trans (ih (fun _ mem => ok _ (.tail _ mem)))
  obtain ⟨cache,done⟩ := h t ext
  rw [propagate_eq]
  dsimp only
  rw [cache,same _ done]

theorem Closed.atStep (h : Closed c d s) (ext : Extends s t)
    (nz : mask d (.result pc home true) ≠ 0) (hit : c.p.graph.sites[pc]!.instruction = .step op y n) :
    Serves d (needs c (mask d (.result pc home true)) op t).1 := by
  simpa [requests,hit] using (h _ rfl nz t ext).2

theorem Closed.param (h : Closed c d s) (at_ : c.params[SSA.Value.param pc home]? = some p)
    (src : v ∈ p.inputs) : Within (mask d (.param pc home)) (taken d v) := by
  by_cases nz : mask d (.param pc home) = 0
  · rw [nz]; exact .zero
  have serve := (h _ rfl nz s .self).2
  simp only [requests,at_] at serve
  exact covers.mp (serve _ (List.mem_map.mpr ⟨v,src,rfl⟩))

theorem Closed.set (h : Closed c d s) (hit : c.p.graph.sites[pc]!.instruction = .step (.set dst w) y n) :
    Within (mask d (.result pc home true)) (used d w) := by
  by_cases nz : mask d (.result pc home true) = 0
  · rw [nz]; exact .zero
  exact serves_value.mp (h.atStep .self nz hit)

theorem Closed.project (h : Closed c d s)
    (hit : c.p.graph.sites[pc]!.instruction = .step (.scalar dst (.project src ⟨true,[]⟩)) y n ∨
      c.p.graph.sites[pc]!.instruction = .step (.borrow dst src ⟨false,[]⟩) y n) :
    Within (mask d (.result pc home true)) (received d src) := by
  by_cases nz : mask d (.result pc home true) = 0
  · rw [nz]; exact .zero
  rcases hit with hit | hit <;> exact serves_binding.mp (h.atStep .self nz hit)

theorem Closed.bin (h : Closed c d s) (ext : Extends s t) (nz : mask d (.result pc home true) ≠ 0)
    (hit : c.p.graph.sites[pc]!.instruction = .step (.bin f dst a b) y n) :
    let r := (operands (operandFacts c) f a b (mask d (.result pc home true)) t).1
    Within r.1 (used d a) ∧ Within r.2 (used d b) := by
  have serve := h.atStep ext nz hit
  simp only [needs,bind,StateT.bind,pure,StateT.pure] at serve
  cases eq : operands (operandFacts c) f a b (mask d (.result pc home true)) t
  simpa [eq] using serve

theorem Solution.atSite (h : Solution c inputs exits d s) (siteIn : site ∈ c.p.graph.sites) :
    Serves d (initial c.p inputs exits site) := fun _ mem =>
  h.roots _ (List.mem_flatMap.mpr ⟨site,Array.mem_toList.mpr siteIn,mem⟩)

theorem Solution.returned (h : Solution c inputs exits d s) (siteIn : site ∈ c.p.graph.sites)
    (hit : site.instruction = .ret ok) (result : r ∈ site.returns) : Within (exits ok r.home) (taken d r.value) := by
  have serve := h.atSite siteIn
  rw [initial,hit] at serve
  exact covers.mp (serve _ (List.mem_map.mpr ⟨r,result,rfl⟩))

theorem Solution.call (h : Solution c inputs exits d s) (siteIn : site ∈ c.p.graph.sites)
    (hit : site.instruction = .step (.call name [] args []) y n) (fromCaller : inputs[name]? = some ms)
    (passed : (b,i) ∈ args.zipIdx) : Within ms[i]! (received d b) := by
  have serve := h.atSite siteIn
  simp only [initial,hit,Worklist.roots,Vive.Core.BitDemand.roots,fromCaller] at serve
  apply serves_binding.mp
  exact fun r mem => serve r (List.mem_flatMap.mpr ⟨(b,i),passed,mem⟩)

theorem Solution.index (h : Solution c inputs exits d s) (siteIn : site ∈ c.p.graph.sites)
    (hit : site.instruction = .step (.byteLoad (.value a b u v) src idx layout) y n ∨
      site.instruction = .step (.octetLoad (.value a b u v) src idx layout) y n) : Within all (used d idx) := by
  have serve := h.atSite siteIn
  rcases hit with hit | hit <;> simpa [initial,hit,Worklist.roots,Vive.Core.BitDemand.roots] using serve

def choice (c : Context) (s : Cache) (cmp : Cmp) (a b : Word) :=
  compare? cmp (wordFacts c a s).1 (wordFacts c b (wordFacts c a s).2).1

theorem Closed.select (h : Closed c d s) (ext : Extends s t) (nz : mask d (.result pc home true) ≠ 0)
    (hit : c.p.graph.sites[pc]!.instruction = .step (.select f dst a b x y) i j)
    (valid : ∀ z, choice c t f a b = some z → z = yes) :
    Within all (used d a) ∧ Within all (used d b) ∧ Within (mask d (.result pc home true)) (used d (if yes then x else y)) := by
  have serve := h.atStep ext nz hit
  unfold choice at valid
  simp only [needs,bind,StateT.bind,pure,StateT.pure] at serve
  cases left : wordFacts c a t with
  | mk first store =>
    cases right : wordFacts c b store with
    | mk last save =>
      simp only [left,right] at serve valid
      cases test : compare? f first last with
      | some take => simpa [test,valid _ test,and_assoc] using serve
      | none =>
        simp only [test,serves_append,serves_value] at serve
        rcases serve with ⟨⟨a,b⟩,x,y⟩
        refine ⟨a,b,?_⟩
        split <;> assumption

end ViveProofs.Optimization.BitDemand.Worklist
