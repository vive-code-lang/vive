-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inlining.Policy

/-! The actual materialized declaration fits the derived budget, accounting
    for generated labels, copies, cleanup paths and the locals header. -/
namespace ViveProofs.Cost.Inlining

open Vive Vive.Source Vive.Surface.Export Vive.Surface.Export.Inlining
open Worklist (weight)

open Surface.CallPlan (frameSlots)

/-- The locals in a first-stage build are the original homes for
    renaming alone or the homes actually allocated during expansion. -/
inductive Materialized (ctx : Context) (d : Declaration) : Array Line → Nat → Prop where
  | plain (off : ctx.selected.isEmpty) : Materialized ctx d (renamed d ctx.symbols) (splitLocals d).1.length
  | inlined (on_ : ctx.selected.isEmpty = false) (calls : expand ctx d {} none (initial d) = .ok () s) :
      Materialized ctx d (assembled d s) s.locals.size

theorem emitted {ctx : Context} : emit ctx d = .ok ls ↔ ∃ k, Materialized ctx d ls k := by
  constructor
  · intro ran
    unfold emit at ran
    split at ran
    · cases Except.ok.inj ran
      exact ⟨_,.plain (by assumption)⟩
    rename_i use_
    simp only [pure_bind] at ran
    obtain ⟨⟨⟨⟩,t⟩,hit,after⟩ := Core.Result.bind_ok ran
    cases Except.ok.inj after
    exact ⟨_,.inlined (Bool.eq_false_iff.mpr use_) (finish hit)⟩
  rintro ⟨_,ok⟩
  cases ok with
  | plain off => simp only [emit,off,if_true]; rfl
  | inlined active ran => simp [emit,active,Surface.Pass.finish,ran,bind,Except.bind,pure,Except.pure]

theorem materialized {ctx : Context}
    (result : rebuild d ctx.symbols ctx.declarations ctx.selected hidden ctx.entryChecks = .ok decl) :
    ∃ width, Materialized ctx d decl.body width := by
  obtain ⟨lines,made,out⟩ := Core.Result.bind_ok result
  cases Except.ok.inj out
  exact emitted.mp made

theorem allocated (h : Allowance ctx root names rate) (intervals : Intervals ctx) (mem : n ∈ names)
    (read_ : ctx.declarations[n]? = some d) (result : Materialized ctx d body count) :
    formals d (n == root) + count ≤ (rate n).slots ∧ body.size + 5 + 3*slots d (n == root) ≤ (rate n).lines := by
  have input := locals d
  cases result with
  | plain =>
    have x := h.width mem read_
    have y := h.length mem read_
    simp only [renamed,Array.size_map,slots] at *
    omega
  | @inlined s _ ran =>
    obtain ⟨width,lines⟩ := h.builds intervals mem read_ ran
    have used : (initial d).locals.size = (splitLocals d).1.length := by simp [initial]
    have space : (initial d).body.size = 0 := by simp [initial]
    rw [used] at width
    rw [space] at lines
    have added : (assembled d s).size ≤ s.body.size + 1 := by
      unfold assembled
      split <;> simp <;> omega
    simp only [slots] at *
    omega

abbrev maxRows := rowLimit - 5

theorem Bill.rebuild (h : Bill ctx i g rate)
    (intervals : Intervals ctx) (member : name ∈ g.physical.order.toList) (row : ctx.declarations[name]? = some d)
    (made : Surface.Export.rebuild d ctx.symbols ctx.declarations ctx.selected hidden ctx.entryChecks = .ok out) :
    ∃ cells, Materialized ctx d out.body cells ∧ formals d (name == i.entry) + cells ≤ frameSlots ∧ out.body.size ≤ maxRows := by
  obtain ⟨n,got⟩ := materialized made
  obtain ⟨width,lines⟩ := allocated h.allowed intervals member row got
  obtain ⟨cap_,bound⟩ := h.within name member
  exact ⟨n,got,Nat.le_trans width cap_,by unfold maxRows; omega⟩

theorem Uniform.rebuild (h : Uniform i g rate) (matched : ctx.declarations = g.decls)
    (intervals : Intervals ctx) (member : name ∈ g.physical.order.toList) (row : ctx.declarations[name]? = some d)
    (made : Surface.Export.rebuild d ctx.symbols ctx.declarations ctx.selected hidden ctx.entryChecks = .ok out) :
    ∃ cells, Materialized ctx d out.body cells ∧ formals d (name == i.entry) + cells ≤ frameSlots ∧ out.body.size ≤ maxRows :=
  (Bill.mk (h.allowed ctx matched) h.within).rebuild intervals member row made

theorem rebuilt (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex) (bare : Export.Bare i.frameIndex)
    (inline_ : (choose g i.entry mode).selected = .inline) (matched : ctx.declarations = g.decls)
    (intervals : Intervals ctx) (member : name ∈ g.physical.order.toList) (row : ctx.declarations[name]? = some d)
    (made : rebuild d ctx.symbols ctx.declarations ctx.selected hidden ctx.entryChecks = .ok out) :
    ∃ cells, Materialized ctx d out.body cells ∧ formals d (name == i.entry) + cells ≤ 256 ∧ out.body.size ≤ 17915 := by
  obtain ⟨rate,ok⟩ := selected p idx bare inline_
  exact ok.rebuild matched intervals member row made

theorem renamed_size (ok : rebuild d symbols decls {} hidden intervals = .ok e) : e.body.size = d.body.size := by
  obtain ⟨_,copied,out⟩ := Core.Result.bind_ok ok
  cases Except.ok.inj out
  simp [emit,pure,Except.pure] at copied
  cases copied
  simp [definition,renamed]

end ViveProofs.Cost.Inlining
