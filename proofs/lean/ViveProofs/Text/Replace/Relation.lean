-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Cursor

/-! Greedy, nonoverlapping substitution of a nonempty sequence.
    The replacement text is emitted at a hit and the next match
    starts after the consumed prefix. -/
namespace ViveProofs.Text

inductive Replaces (pat rep : List Char) : List Char → List Char → Prop
  | stop : Replaces pat rep [] []
  | hit (present : pat ≠ []) (tail : Replaces pat rep xs ys) : Replaces pat rep (pat ++ xs) (rep ++ ys)
  | skip (notHere : ∀ tail, x::xs ≠ pat ++ tail) (tail : Replaces pat rep xs ys) :
      Replaces pat rep (x::xs) (x::ys)

theorem Replaces.short (len : width xs < width pat) : Replaces pat rep xs xs := by
  induction xs with
  | nil => exact .stop
  | cons hd t ih =>
    refine .skip ?_ (ih (by simp only [width_cons] at len; omega))
    intro tail e; rw [e,width_append] at len; omega

theorem Replaces.same (h : Replaces pat rep xs ys) (k : Replaces pat rep other zs) (eq : xs = other) : ys = zs := by
  induction h generalizing other zs with
  | stop =>
    cases k with
    | stop => rfl
    | hit ne _ => exact (ne (List.append_eq_nil_iff.mp eq.symm).1).elim
    | skip _ _ => cases eq
  | hit ne _ ih =>
    cases k with
    | stop => exact (ne (List.append_eq_nil_iff.mp eq).1).elim
    | hit _ t => rw [ih t (List.append_cancel_left eq)]
    | skip no _ => exact (no _ eq.symm).elim
  | skip no _ ih =>
    cases k with
    | stop => cases eq
    | hit _ t => exact (no _ eq).elim
    | skip _ t => rw [(List.cons.inj eq).1,ih t (List.cons.inj eq).2]

theorem Replaces.scan (h : Replaces pat rep xs ys) (step : σ → Char → σ)
    (equiv : ∀ s, pat.foldl step s = rep.foldl step s) (init : σ) :
    xs.foldl step init = ys.foldl step init := by
  induction h generalizing init with
  | stop => rfl
  | hit _ _ ih => rw [List.foldl_append,List.foldl_append,equiv,ih]
  | skip _ _ ih => exact ih _

end ViveProofs.Text
