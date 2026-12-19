-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Formation

/-! The representation order distinguishes a declared list of
    possible parents from its normalized join. A stronger solution
    uses that order for all arrivals, retaining exact slot values. -/
namespace ViveProofs.Typing.Producer.Order
open Vive.Core Vive.Core.Typing Vive.Analysis

abbrev LE (g : Env) := (Check.frames g.slots).le

private theorem below_iff : States.Below slot n a b ↔ Weakens slot a b ∧ (unprojected b → a ≠ b → States.Plain n b) := by
  constructor
  · intro h
    refine ⟨States.weakens h,?_⟩
    rcases h with eq | ⟨_,rfl,_⟩ | ⟨_,_,ok,_⟩
    · exact fun _ bad => (bad eq).elim
    · intro h; contradiction
    exact fun _ _ => ok
  rintro ⟨h,ok⟩
  rcases h with eq | forget | ⟨r,t,u,sub⟩
  · exact .inl eq
  · exact .inr (.inl forget)
  by_cases eq : a = b
  · exact .inl eq
  exact .inr (.inr ⟨r,t,ok u eq,sub⟩)

theorem aligned (layout : Check.Join.Aligned g slots) : LE g = (Check.frames slots).le := by
  have cells (i : Nat) : Weakens (g.slots[i]?.getD default) = Weakens (slots[i]?.getD default) := by
    by_cases hi : i < slots.size
    · simpa [Env.slot,getElem!_def,hi,getElem!_pos slots i hi] using layout.cell i hi
    have hh : ¬i < g.slots.size := by rwa [layout.width]
    simp [getElem?_neg slots i hi,getElem?_neg g.slots i hh]
  funext a b
  simp only [LE,Check.frames,Domain.arrays_iff,States.domain,below_iff,layout.width,cells]

theorem discipline (made : Issued q c t) :
    let g := env p q.decl plan
    Discipline g c.slots (Formed g q.code facts) (LE g) := by
  let g := env p q.decl plan
  refine ⟨fun _ => (Check.frames g.slots).refl _,Formed.width,?_⟩
  intro pc a b u l r join
  obtain ⟨formed,_⟩ := made.discipline.merge l r join
  obtain ⟨left,right,_⟩ := Check.joinLive_principal (made.form_iff.mp l.legal) (made.form_iff.mp r.legal) join
  rw [aligned made.aligned]
  exact ⟨formed,left,right⟩

private theorem set_cell (h : LE g a b) (i : Nat) (v : SlotState) : LE g (a.setIfInBounds i v) (b.setIfInBounds i v) := by
  obtain ⟨size,all⟩ := (Domain.arrays_iff _).mp h
  refine (Domain.arrays_iff _).mpr ⟨by simpa using size,?_⟩
  intro j x y hx hy
  have ha : j < a.size := by simpa using (Array.getElem?_eq_some_iff.mp hx).1
  have hb : j < b.size := size ▸ ha
  simp only [Array.getElem?_setIfInBounds] at hx hy
  by_cases eq : i = j
  · subst i
    simp [ha,hb] at hx hy
    rw [←hx,←hy]
    exact (Typing.Context.slots g j).refl _
  simp [eq] at hx hy
  exact all j _ _ hx hy

private theorem changes (h : LE g a b) (xs : List (Nat × SlotState)) : LE g (applyChanges a xs) (applyChanges b xs) := by
  induction xs generalizing a b with
  | nil => exact h
  | cons pair rest ih => exact ih (set_cell h pair.1 pair.2)

private theorem present {f : Frame} (hi : i < f.size) (eq : f[i]! = x) : f[i]? = some x := by
  rw [getElem?_pos f i hi,←getElem!_pos f i hi,eq]

private theorem retired (le : LE g a b) (fit : Fits g a b) (ready : Check.Flow.Retirement.Ready g b op) :
    LE g (retire g a op) (retire g b op) := by
  have size := fit.retired op
  obtain ⟨_,old⟩ := (Domain.arrays_iff _).mp le
  refine (Domain.arrays_iff _).mpr ⟨size.1.trans size.2.1.symm,?_⟩
  intro i x y hx hy
  have bound := size.1 ▸ (Array.getElem?_eq_some_iff.mp hx).1
  have first_ : (retire g a op)[i]! = x := by simp [getElem!_def,hx]
  have last : (retire g b op)[i]! = y := by simp [getElem!_def,hy]
  rcases ready.effects (i:=i) fit with ⟨l,r⟩ | plain
  · exact old i x y (present (fit.1 ▸ bound) (l.symm.trans first_)) (present (fit.2.1 ▸ bound) (r.symm.trans last))
  have weak := size.get i
  rw [hx,hy] at weak
  rw [last] at plain
  exact below_iff.mpr ⟨weak,fun _ _ => plain⟩

private theorem progress (h : Typing.Context.Below g a b) (width : b.frame.size = g.slots.size)
    (ready : Check.Flow.Retirement.Ready g b.frame op) : Typing.Context.Below g (advance g a op side) (advance g b op side) := by
  have weak : Weaker g a b := Typing.Context.fits h width
  have fit := weak.1.retired op
  refine ⟨?_,(VacantSuffix.fact_weaker weak.2).imp_right Eq.symm⟩
  simp only [advance,result,fit.writes]
  exact changes (retired h.1 weak.1 ready) _

theorem next (ready : WindowsReady g code at_) (present : at_ pc = some b) (read : code[pc]? = some ins) (h : Typing.Context.Below g a b)
    (width : b.frame.size = g.slots.size) (edge : Next g pc a ins k out) :
    ∃ u, Next g pc b ins k u ∧ Typing.Context.Below g out u := by
  cases edge with
  | jump => exact ⟨_,.jump,h⟩
  | preflight w => exact ⟨_,.preflight w,h⟩
  | success => exact ⟨_,.success,progress h width (ready present read)⟩
  | refusal ok =>
    refine ⟨_,.refusal ?_,progress h width (ready present read)⟩
    unfold refuses at *
    rcases h.2 with eq | eq <;> simp_all [VacantSuffix.put?]

def Accepts (g : Env) (a : Flow.AtPC) (k : Nat) (out : Point) := Found (a k) (Typing.Context.Below g out)

structure Solution (g : Env) (code : Array Instr) (a : Flow.AtPC) : Prop where
  scope : Flow.Bounded g code a
  entry : 0 < code.size → Accepts g a 0 ⟨Typing.entry g,none⟩
  next : ∀ pc s ins, a pc = some s → code[pc]? = some ins →
    ∀ k out, Next g pc s ins k out → k < code.size ∧ Accepts g a k out

private theorem Accepts.weak (h : Accepts g a pc s) (scope : Flow.Bounded g code a) (hi : pc < code.size) : Flow.Accepts g a pc s := by
  obtain ⟨v,here,le⟩ := h
  exact ⟨v,here,Typing.Context.fits le (scope _ (List.mem_range.mpr hi) _ (Option.mem_toList.mpr here)).1⟩

theorem Solution.solution (h : Solution g code a) : Flow.Solution g code a := by
  refine ⟨h.scope,fun hi => (h.entry hi).weak h.scope hi,?_⟩
  intro pc s ins hit fetch k out next_
  obtain ⟨bound,le⟩ := h.next pc s ins hit fetch k out next_
  exact ⟨bound,le.weak h.scope bound⟩

def Finer (g : Env) (code : Array Instr) (a b : Flow.AtPC) :=
  ∀ pc < code.size, ∀ s, a pc = some s → Accepts g b pc s

theorem same (one : Finer g code a b) (two : Finer g code b a) (hi : i < code.size) : a i = b i := by
  cases hit : a i
  · cases got : b i
    · rfl
    obtain ⟨_,no,_⟩ := two _ hi _ got
    rw [hit] at no
    contradiction
  obtain ⟨v,found,h⟩ := one _ hi _ hit
  obtain ⟨u,slot,j⟩ := two _ hi _ found
  cases Option.some.inj (hit.symm.trans slot)
  rw [found]
  exact congrArg some ((Typing.Context.domain g).antisymm h j)

end ViveProofs.Typing.Producer.Order
