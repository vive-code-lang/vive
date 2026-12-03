-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.Interface
import Vive.Core.Result

namespace ViveProofs.Effects.Api
open Vive.Surface
open Driver (Interface)
open Vive.Core.Result (bind_ok)

def table (i : Interface) := Std.HashMap.ofList (i.checked.functions.toList.map fun f => (f.decl.name.text,f))

def scheme? (i : Interface) (n : String) :=
  let schemes := Std.HashMap.ofList (i.checked.numericSchemes.toList.map fun s => (s.decl.name.text,s))
  if i.publicNames.contains n then schemes[i.publicNames.getD n n]? else none

/-- A visible canonical row for a bulk query, or a successful entry
    lookup with no scheme occupying the requested name. -/
def Selected (i : Interface) (entry : Option String) (n : String) (f : CheckedFunction) : Prop :=
  match entry with
  | none => ∃ key, i.publicNames[n]? = some key ∧ (table i)[key]? = some f
  | some x => n = x ∧ scheme? i x = none ∧ Driver.Interface.lookup i x = Except.ok f

theorem Selected.unique (a : Selected i request n f) (b : Selected i request n g) : f = g := by
  cases request with
  | some x => exact Except.ok.inj (a.2.2.symm.trans b.2.2)
  | none =>
    obtain ⟨_,eq,one⟩ := a
    obtain ⟨_,hit,two⟩ := b
    cases Option.some.inj (eq.symm.trans hit)
    exact Option.some.inj (one.symm.trans two)

private theorem missing {opt : Option α} (h : ∀ a, opt ≠ some a) : opt = none := by
  cases opt <;> simp_all

private theorem single {i : Interface} (ok : i.selectApi (some x) = .ok (fs,ss)) :
    (n,f) ∈ fs ↔ Selected i (some x) n f := by
  unfold Interface.selectApi at ok
  simp only [Selected,scheme?]
  dsimp only at ok
  split at ok <;> rename_i h
  · simp only [h,if_pos]
    split at ok
    · rename_i hit
      cases ok
      simp [hit]
    · rename_i miss
      obtain ⟨_,take,ok⟩ := bind_ok ok
      cases ok
      simp [take,missing miss,eq_comm]
  · obtain ⟨_,take,ok⟩ := bind_ok ok
    cases ok
    simp [h,take,eq_comm]

private theorem contributes {α β : Type} {act : α → β → Except String (ForInStep β)} {xs : List α} {init out : β}
    (p : β → Prop) (add : α → Prop) (run : forIn xs init act = .ok out)
    (step : ∀ x a b, act x a = .ok b → ∃ s, b = .yield s ∧ (p s ↔ p a ∨ add x)) :
    p out ↔ p init ∨ ∃ x ∈ xs, add x := by
  induction xs generalizing init with
  | nil => cases run; simp
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨_,read,rest⟩ := bind_ok run
    obtain ⟨_,rfl,eq⟩ := step _ _ _ read
    rw [ih rest,eq]
    simp [or_assoc]

private abbrev State := MProd (Array (String × CheckedFunction)) (Array (String × NumericScheme))

private theorem bulk {i : Interface} (ok : i.selectApi none = .ok (fs,ss)) : (n,f) ∈ fs ↔ Selected i none n f := by
  unfold Interface.selectApi at ok
  dsimp only at ok
  obtain ⟨⟨_,_⟩,run,done_⟩ := bind_ok ok
  cases done_
  rw [Std.HashMap.forIn_eq_forIn_toList] at run
  have members := contributes (fun a : State => (n,f) ∈ a.1)
    (fun e : String × String => n = e.1 ∧ (table i)[e.2]? = some f) run (by
      rintro ⟨k,key⟩ a b step
      dsimp only at step
      split at step <;> rename_i hit
      all_goals
        split at step <;> cases step <;> refine ⟨_,rfl,?_⟩ <;> simp [table,hit,eq_comm]
      all_goals exact fun _ found => (hit _ found.symm).elim)
  simp [Std.HashMap.mem_toList_iff_getElem?_eq_some] at members
  rw [members]
  constructor
  · rintro ⟨_,v,hit,rfl,eq⟩; exact ⟨v,hit,eq⟩
  · rintro ⟨v,hit,eq⟩; exact ⟨n,v,hit,rfl,eq⟩

theorem selection {i : Interface} (ok : i.selectApi entry = .ok (fs,ss)) : (n,f) ∈ fs ↔ Selected i entry n f := by
  cases entry <;> first | exact bulk ok | exact single ok

end ViveProofs.Effects.Api
