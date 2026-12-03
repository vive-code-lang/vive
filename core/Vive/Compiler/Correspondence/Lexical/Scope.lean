-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Block

/-! Only unshadowed authored bindings can change during a block.
    The update relation preserves all binding identities, hidden
    range state and every older binding shadowed by a nearer one. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Scope

def visible (seen : List Binding) : Binding → Prop
  | .named name => Binding.named name ∉ seen
  | _ => False

inductive Update : List Binding → Scope → Scope → Prop where
  | nil : Update seen [] []
  | cons (value : visible seen k ∨ v = w) (rest : Update (k::seen) xs ys) :
      Update seen ((k,v)::xs) ((k,w)::ys)

theorem Update.keys (h : Update seen s t) : s.map Prod.fst = t.map Prod.fst := by
  induction h <;> simp_all

@[refl] theorem Update.refl (seen) (s) : Update seen s s := by
  induction s generalizing seen with
  | nil => exact .nil
  | cons a xs ih => cases a; exact .cons (.inr rfl) (ih _)

theorem Update.trans (h : Update seen s t) (k : Update seen t u) : Update seen s u := by
  induction h generalizing u with
  | nil => exact k
  | cons l _ ih =>
    cases k with
    | cons r k =>
      apply Update.cons _ (ih k)
      rcases l with v|rfl
      · exact .inl v
      · exact r

theorem Update.weaken (h : Update seen s t) (sub : more ⊆ seen) : Update more s t := by
  induction h generalizing more with
  | nil => exact .nil
  | @cons seen k v w _ _ head _ ih =>
    apply Update.cons _ (ih (List.cons_subset_cons _ sub))
    rcases head with h|e
    · left
      cases k with
      | named n => exact fun hit => h (sub hit)
      | subject | cursor | limit => cases h
    · exact .inr e

theorem Update.tail (h : Update [] (a::s) t) : Update [] s t.tail := by
  cases a
  cases h with
  | cons _ k => exact k.weaken (List.nil_subset _)

theorem Update.assign (s : Scope) (ok : Binding.named n ∉ seen) : Update seen s (s.assign (.named n) w) := by
  induction s generalizing seen with
  | nil => exact .nil
  | cons pair xs ih =>
    rcases pair with ⟨k,x⟩
    by_cases h : Binding.named n = k
    · subst k; rw [Scope.assign,if_pos rfl]; exact .cons (.inl ok) (Update.refl _ _)
    · rw [Scope.assign,if_neg h]; exact .cons (.inr rfl) (ih (by simp [ok,h]))

end Scope

def Changed (s : Scope) : Flow → Prop
  | .inl t | .inr (.again t) | .inr (.leave t) => Scope.Update [] s t
  | .inr (.answer _) => True

theorem Changed.before (h : Changed t u) (k : Scope.Update [] s t) : Changed s u := by
  rcases u with s|(l|r|v) <;> first | exact k.trans h | exact h

theorem Changed.pop (h : Changed (x::s) out) : Changed s (Flow.pop out) := by
  rcases out with s|(l|r|v) <;> first | exact Scope.Update.tail h | exact h

def Preserves (body : Action) := ∀ {s tr out}, body s tr out → Changed s out

theorem Computation.run_map (c : Computation α) (f : α → β) :
    (c.bind (fun a => .done (f a))).Run log x ↔ ∃ a, c.Run log a ∧ x = f a := by
  induction c generalizing log with
  | done y => simp [Computation.bind,and_assoc]
  | ask n args k ih =>
    constructor
    · intro h; cases h with
      | ask r =>
        obtain ⟨v,u,eq⟩ := (ih _).mp r
        exact ⟨v,.ask u,eq⟩
    · rintro ⟨v,h,eq⟩
      cases h with
      | ask r => exact .ask ((ih _).mpr ⟨v,r,eq⟩)

namespace Preserves
variable {r s : Action}

theorem after (a : Preserves r) (b : Preserves s) : Preserves (Lexical.after r s) := by
  rintro vars tr out ⟨u|sig,_,_,first,rest,_⟩
  · exact (b rest).before (a first)
  · obtain ⟨_,rfl⟩ := rest
    exact a first

theorem select (a : Preserves r) (b : Preserves s) : Preserves (Lexical.select e r s) := by
  rintro vars tr out ⟨_,_,_,test,rest,_⟩
  obtain ⟨t,_,rfl⟩ := (Computation.run_map _ _).mp test
  cases t with
  | none => obtain ⟨_,rfl⟩ := rest; exact True.intro
  | some v =>
    by_cases h : v = 1 <;> simp [decideBranch,h,Region.cases] at rest
    · exact a rest
    · exact b rest

theorem leave : Preserves (.pure (fun vars => .inr (.leave vars))) := by
  rintro vars _ _ ⟨_,rfl⟩
  exact Scope.Update.refl _ _

theorem loop {cond : Scalar} (h : Preserves r) : Preserves (.Repeat (iteration cond r)) := by
  have step : Preserves (Lexical.select cond r (.pure (fun vars => .inr (.leave vars)))) := select h leave
  intro vars tr out w
  induction w with
  | stop last =>
    obtain ⟨s,_,_,l,⟨_,eq⟩,_⟩ := last
    have updated := step l
    rcases s with xs|(l|r|a) <;> cases eq <;> exact updated
  | more first _ ih =>
    obtain ⟨s,_,_,l,⟨_,eq⟩,_⟩ := first
    have updated := step l
    rcases s with xs|(l|r|a) <;> cases eq <;> exact ih.before updated

theorem assign : Preserves (Computation.action (enter false n d e)) := by
  intro vars _ _ h
  obtain ⟨a,_,rfl⟩ := (Computation.run_map _ _).mp h
  cases a with
  | none => exact True.intro
  | some w => exact Scope.Update.assign vars (by simp)

theorem declare (h : Preserves r) :
    Preserves (Lexical.after (Computation.action (enter true n d e)) (r.seq (.pure Flow.pop))) := by
  rintro vars _ _ ⟨_,_,_,input,rest,_⟩
  obtain ⟨a,_,rfl⟩ := (Computation.run_map _ _).mp input
  cases a with
  | none => obtain ⟨_,rfl⟩ := rest; exact True.intro
  | some x =>
    obtain ⟨_,_,_,run,⟨_,rfl⟩,_⟩ := rest
    exact (h run).pop

end Preserves

end Vive.Compiler.Correspondence.Lexical
