-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Formula.Correspondence

/-!
# Grouped results evaluate in declaration order

The first formula receives the initial state. The rest run at its
resulting state, so every effect occurs in the declared order.
Each result has its own declared kind and fits its wire width.
A preflight failure returns before beginning the first formula.
-/

namespace ViveProofs.Arithmetic.Ambient.Formula

open Vive.IEEE Vive.IEEE.Ambient Vive.IEEE.Ambient.Formula

theorem kind_iff (a b : FormulaResult) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> simp <;> rfl

theorem row_cons (ctx : Context σ) (p : Precision) (e : Expression) (k : FormulaResult) :
    row ctx p (e::es) (k::ks) start wires stop ↔
    ∃ v mid rest, (meaning ctx p e).value start v mid ∧ v.kind = k ∧ row ctx p es ks mid rest stop ∧
      wires = v.wire::rest := by
  simp only [row,bind_iff,kind_iff]
  constructor
  · rintro ⟨v,mid,first,tail⟩
    split at tail
    · obtain ⟨vs,_,more,eq,rfl⟩ := tail
      exact ⟨v,mid,vs,first,(kind_iff ..).mp (by assumption),more,eq⟩
    · contradiction
  · rintro ⟨v,mid,vs,first,eq,more,rfl⟩
    exact ⟨v,mid,first,by rw [if_pos ((kind_iff ..).mpr eq)]; exact ⟨_,_,more,rfl,rfl⟩⟩

theorem value_fit (v : Value p) : v.wire.toNat < 2^(resultPort p v.kind).width := by
  cases v with
  | number x => rw [Value.wire,wordBits_nat]; exact x.isLt
  | predicate b => exact (Value.wire (p := p) (.predicate b)).toNat_lt
  | integer x => exact x.toNat_lt

theorem row_fit (h : row ctx p es ks start ws stop) : Supplied (ks.map (resultPort p)) ws := by
  induction es generalizing ks start ws with
  | nil =>
    cases ks with
    | nil => cases h.1; exact True.intro
    | cons => contradiction
  | cons e es ih =>
    cases ks with
    | nil => contradiction
    | cons k ks =>
      obtain ⟨v,_,_,_,rfl,more,rfl⟩ := (row_cons ..).mp h
      exact ⟨value_fit v,ih more⟩

theorem preflight (host : Host σ) (p : Program) :
    perform host p args start none stop ↔ args = none ∧ stop = start := by
  cases args <;> simp [perform, bind_iff, pure_iff]

theorem staged (host : Host σ) (p : Program) :
    perform host p args start (some values) stop ↔ ∃ inputs, args = some inputs ∧
      row ⟨host,p.style,inputs⟩ p.precision p.terms p.results start values stop := by
  cases args <;> simp [perform,bind_iff,pure_iff]

theorem output_fit (h : Program.Exec p host xs start (some values) stop) : Supplied p.outputs values := by
  obtain ⟨_,_,got⟩ := (staged host p).mp h.2
  exact row_fit got

end ViveProofs.Arithmetic.Ambient.Formula
