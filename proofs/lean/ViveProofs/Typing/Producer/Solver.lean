-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Order

/-! In the absence of return-window promotion, the independent
    solver is also least in the representation order. -/
namespace ViveProofs.Typing.Producer.Order
open Vive.Core Vive.Core.Typing Vive.Analysis
open Propagation (at_index includes_weaken within)

private theorem index {i : Nat} : Flow.lookup t i = some s ↔ t[i]? = some (some s) := by
  unfold Flow.lookup
  cases t[i]? <;> simp

private theorem accept (h : Flow.Includes g t (k,out)) : Accepts g (Flow.lookup t) k out := by
  obtain ⟨v,hit,le⟩ := h
  cases v
  · contradiction
  exact ⟨_,index.mpr hit,le⟩

theorem inferred_solution (path : Flow.Inferred g code t) (scope : Flow.Bounded g code (Flow.lookup t)) :
    Solution g code (Flow.lookup t) := by
  have standard := (Flow.principal path scope).1
  refine ⟨scope,fun hi => ?_,fun pc s ins hit fetch k out edge => ?_⟩
  · have start : Flow.Includes g (Flow.start g code) (0,⟨Typing.entry g,none⟩) :=
      ⟨_,by simp [Flow.start,Propagation.start,Flow.rules,hi],(Typing.Context.optional g).refl _⟩
    exact accept (includes_weaken path.closed.1 start)
  exact ⟨(standard.next pc s ins hit fetch k out edge).1,accept (path.closed.2 pc s ins (index.mp hit) fetch k out edge)⟩

private def table (code : Array Instr) (at_ : Flow.AtPC) := Array.ofFn fun i : Fin code.size => at_ i

private theorem get (hi : pc < code.size) : (table code at_)[pc]? = some (at_ pc) := by simp [table,hi]

private theorem includes (hi : pc < code.size) : Flow.Includes g (table code at_) (pc,s) ↔ Accepts g at_ pc s := by
  simp only [Flow.Includes,Propagation.Includes,Flow.rules,get hi,Option.some.injEq,exists_eq_left']
  cases h : at_ pc
  · simp [Accepts,Found,h]; intro bad; contradiction
  simp only [Accepts,h,Found,Option.some.injEq,exists_eq_left']
  rfl

private theorem initial (valid : Solution g code at_) : (Flow.tables g).le (Flow.start g code) (table code at_) := by
  refine (Domain.arrays_iff _).mpr ⟨by simp [Flow.start,Propagation.start,Flow.rules,table],?_⟩
  intro pc x y hx hy
  have bound : pc < code.size := by simpa [table] using (Array.getElem?_eq_some_iff.mp hy).1
  by_cases root : pc = 0
  · subst pc
    obtain ⟨v,hv,fit⟩ := (includes bound).mpr (valid.entry bound)
    cases Option.some.inj (hv.symm.trans hy)
    simp [Flow.start,Propagation.start,Flow.rules,bound] at hx
    rw [←hx]; exact fit
  have nil : (Flow.start g code)[pc]? = some none := by
    simp [Flow.start,Propagation.start,Flow.rules,Array.getElem?_setIfInBounds,Ne.symm root,bound]
  cases Option.some.inj (nil.symm.trans hx)
  rw [get bound] at hy
  cases y
  · trivial
  exact (valid.scope pc (List.mem_range.mpr bound) _ (Option.mem_toList.mpr (Option.some.inj hy))).1

private theorem finer (le : (Flow.tables g).le sub (table code at_)) : Finer g code (Flow.lookup sub) at_ :=
  fun _ hi _ hit => (includes hi).mp (at_index le (index.mp hit))

theorem least (mono : WindowsReady g code at_) (valid : Solution g code at_) (inferred : Flow.Inferred g code t) :
    Finer g code (Flow.lookup t) at_ := by
  obtain ⟨_,path,le⟩ := within (code:=code) (initial valid) (by
    intro a le pc s ins hit fetch k out edge
    have bound := (Array.getElem?_eq_some_iff.mp fetch).1
    obtain ⟨b,found,weak⟩ := finer le pc bound s (index.mpr hit)
    have width := (valid.scope _ (List.mem_range.mpr bound) _ (Option.mem_toList.mpr found)).1
    obtain ⟨u,step,lt⟩ := next mono found fetch weak width edge
    obtain ⟨inside,v,active,small⟩ := valid.next pc b ins found fetch k u step
    exact (includes inside).mpr ⟨v,active,(Typing.Context.domain g).trans lt small⟩)
  rw [inferred.unique path]
  exact finer le

end ViveProofs.Typing.Producer.Order
