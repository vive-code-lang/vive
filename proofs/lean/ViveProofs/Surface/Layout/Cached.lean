-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Finite

/-! Once the aggregate names of a type have stored layouts,
    its word count uses only those layouts and the result tags.
    The record and variant declarations can be arbitrarily deep. -/
namespace ViveProofs.Surface.Layout
open Vive.Surface

def Covered (e : TypeEnv) (n : String) := n ∈ e.records ∨ n ∈ e.sums → n ∈ e.layouts

def Ready (e : TypeEnv) : Ty → Prop
  | .named n => Covered e n
  | .result a b => Ready e a ∧ Ready e b
  | _ => True

def slots (layouts : LayoutTable) : Ty → Nat
  | .named n => (layouts[n]?.map ValueLayout.width).getD 1
  | .result a b => 1 + max (slots layouts a) (slots layouts b)
  | _ => 1

theorem Ready.measure (h : Ready e t) : Measure e t (slots e.layouts t) := by
  induction t with
  | named k =>
    cases mem : e.layouts[k]? with
    | some w => simpa [slots,mem] using Measure.known mem
    | none =>
      have no : k ∉ e.layouts := by simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,mem]
      have rec_ : k ∉ e.records := fun r => no (h (.inl r))
      have alt : k ∉ e.sums := fun r => no (h (.inr r))
      simpa [slots,mem] using Measure.scalar mem (Std.HashMap.getElem?_eq_none rec_) (Std.HashMap.getElem?_eq_none alt)
  | result _ _ x y => exact Measure.result (x h.1) (y h.2)
  | _ => exact .atom trivial

def Complete (e : TypeEnv) := ∀ n, Covered e n

theorem Complete.ready (h : Complete e) (t) : Ready e t := by
  induction t <;> simp [Ready, *]
  exact h _

theorem Complete.width (h : Complete e) (t) : e.width t = slots e.layouts t := (h.ready t).measure.width

theorem Complete.finite (h : Complete e) : WellFounded (Below e) := ⟨fun t => (h.ready t).measure.finite⟩

end ViveProofs.Surface.Layout
