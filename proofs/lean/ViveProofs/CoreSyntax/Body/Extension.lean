-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Body.Label

/-! The effect of lowering a physical statement. Previously emitted code
    and label addresses are preserved. Newly generated labels belong to
    the emitted interval and have names reserved to the lowering pass. -/
namespace ViveProofs.CoreSyntax.Body
open Vive.Core

inductive Internal : List Char → Prop where
  | tail : Internal ("tail ".toList ++ rest)
  | parallel : Internal ("parallel ".toList ++ rest)
  | arm : Internal ("case ".toList ++ rest)
  | refusal : Internal "return err".toList

theorem Internal.space (h : Internal chars) : ' ' ∈ chars := by
  cases h with
  | refusal => decide
  | tail | parallel | arm => exact List.mem_append.mpr (.inl (by decide))

theorem Internal.private_ {name : String} (h : Internal name.toList) : ¬ Header.Name name := by
  intro name_
  exact name_.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide) h.space

/-- The header and linked metadata carried across body expansion. -/
def header (p : Proc) : Proc := {p with locals := [], labels := [], body := #[], tabulate := none}

abbrev Address := String × Nat

def Generated (start stop : Nat) (addr : Address) :=
  Internal addr.1.toList ∧ start ≤ addr.2 ∧ addr.2 < stop

structure Expansion (p q : Proc) : Prop where
  header : Body.header q = Body.header p
  code : p.body.toList <+: q.body.toList
  labels : ∃ fresh, q.labels = fresh ++ p.labels ∧ ∀ addr ∈ fresh, Generated p.body.size q.body.size addr

theorem Expansion.size (e : Expansion p q) : p.body.size ≤ q.body.size := e.code.length_le

theorem Expansion.straight (sig : Body.header q = Body.header p) (code : p.body.toList <+: q.body.toList)
    (same : q.labels = p.labels) : Expansion p q :=
  ⟨sig,code,[],same,by simp⟩

theorem Expansion.refl (p : Proc) : Expansion p p := .straight rfl List.prefix_rfl rfl

theorem Expansion.trans (a : Expansion p q) (b : Expansion q r) : Expansion p r := by
  obtain ⟨xs,first,x⟩ := a.labels
  obtain ⟨ys,last,y⟩ := b.labels
  refine ⟨b.header.trans a.header, a.code.trans b.code, ys ++ xs, by simp [first,last],?_⟩
  intro addr mem
  rcases List.mem_append.mp mem with hy | hx
  · obtain ⟨name,lo,hi⟩ := y addr hy
    exact ⟨name, Nat.le_trans a.size lo, hi⟩
  · obtain ⟨name,lo,hi⟩ := x addr hx
    exact ⟨name,lo,Nat.lt_of_lt_of_le hi b.size⟩

theorem Expansion.push (p : Proc) (line : Line) : Expansion p {p with body := p.body.push line} :=
  .straight rfl (by simp) rfl

theorem Expansion.append (p : Proc) (xs : Array Line) (labels : List Address)
    (valid : ∀ addr ∈ labels, Generated p.body.size (p.body.size + xs.size) addr) :
    Expansion p {p with body := p.body ++ xs, labels := labels ++ p.labels} := by
  exact ⟨rfl,by simp,labels,rfl,by simpa using valid⟩

/-- An invariant of every successful state transition in a list loop
    also holds on exit, including a transition that ends the loop. -/
theorem forIn_members {inv : σ → Prop} {step : α → σ → Result (ForInStep σ)} {xs : List α}
    (start : inv initial) (advance : ∀ x ∈ xs, ∀ state, inv state → ∀ tr, step x state = .ok tr →
      match tr with | .done a | .yield a => inv a)
    (read : forIn xs initial step = .ok out) : inv out := by
  induction xs generalizing initial with
  | nil =>
    rw [List.forIn_nil] at read
    cases read
    exact start
  | cons x xs ih =>
    rw [List.forIn_cons] at read
    obtain ⟨tr,act,rest⟩ := Result.bind_ok read
    have next := advance x (.head _) initial start tr act
    cases tr with
    | done a => cases rest; exact next
    | yield a => exact ih next (fun y hy => advance y (.tail _ hy)) rest

theorem forIn_keeps {inv : σ → Prop} {step : α → σ → Result (ForInStep σ)} {xs : List α}
    (start : inv initial) (advance : ∀ x state, inv state → ∀ tr, step x state = .ok tr →
      match tr with | .done a | .yield a => inv a)
    (read : forIn xs initial step = .ok out) : inv out := by
  exact forIn_members start (fun x _ => advance x) read

end ViveProofs.CoreSyntax.Body
