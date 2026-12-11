-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Resolution.Catalog
import ViveProofs.Packages.Resolution.Owner
import ViveProofs.Packages.Resolution.Target

/-! One checked source binding introduces one dispatch entry while
    retaining prior entries. Families name their associated type expressions
    and receive the nominal constructor parameters in declaration order. -/
namespace ViveProofs.Packages.Resolution
open Vive.Core Methods

theorem Binding.insertion (before) (item offered) :
    Offered (Binding.insert before item) offered ↔ offered = item ∨ Offered before offered := by
  cases item <;> cases offered <;> simp [Methods.Binding.insert,Offered]

inductive Supplies (b : MethodBinding) (dest : Proc) : Binding → Prop where
  | tuple (fixed : b.openArity = 0) (simple : b.params = []) :
      Supplies b dest (.tuple b.types dest.name)
  | receiver (open_ : b.openArity ≠ 0) (simple : b.params = []) (nominal : b.types = [.named n args]) :
      Supplies b dest (.receiver (.named n args) dest.name)
  | family (generic : b.params ≠ []) (fixed : b.openArity = 0)
      (shape : b.types = .named n (b.params.map Ty.var) :: ts) :
      Supplies b dest (.family n ⟨b.params,ts,dest.name⟩)

def ReadOnly (m dest : Proc) := m.interfaceMember.isSome → m.requiredReadOnly ⊆ dest.requiredReadOnly

private theorem single (simple : b.params = []) (args : OpenArguments b m receiver)
    (hit : singleBinding b dest receiver current = .ok result) : Supplies b dest result := by
  unfold singleBinding at hit
  rcases args.2 with ⟨fixed,none_⟩ | ⟨open_,_,n,ts,nominal,some_⟩
  · simp only [none_] at hit
    split at hit
    case isTrue => cases hit
    cases hit
    exact .tuple fixed simple
  · simp only [some_] at hit
    split at hit
    case isTrue => cases hit
    cases hit
    exact .receiver open_ simple nominal

private theorem family (generic : b.params ≠ []) (zero : b.openArity = 0)
    (hit : familyBinding b dest = .ok result) : Supplies b dest result := by
  unfold familyBinding at hit
  split at hit
  case h_2 => cases hit
  rename_i n tys ts shape
  split at hit
  case isFalse => cases hit
  rename_i labels
  cases hit
  exact .family generic zero (by rw [shape,eq_of_beq labels])

private theorem skipped {cond : Prop} [Decidable cond] {rest : Result α} {msg : String}
    (ok : (if cond then .error msg else rest) = .ok result) : rest = .ok result := by
  split at ok
  · cases ok
  · exact ok

private theorem checked (hit : checkInterface b m dest current = .ok ()) :
    m.requiredReadOnly ⊆ dest.requiredReadOnly := by
  have ok := skipped (skipped hit)
  simp only [pure_bind] at ok
  split at ok
  case isFalse => cases ok
  rename_i access
  intro k use_
  simpa using List.all_eq_true.mp access k use_

theorem installed (hit : selectBinding b m dest receiver current = .ok result)
    (args : OpenArguments b m receiver) (allows : b.params ≠ [] → m.interfaceMember ≠ none ∧ b.openArity = 0) :
    ReadOnly m dest ∧ Supplies b dest result := by
  unfold selectBinding at hit
  split at hit
  · obtain ⟨_,ok,rest⟩ := Result.bind_ok hit
    refine ⟨fun _ => checked ok,?_⟩
    by_cases simple : b.params = []
    · simp only [simple,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,if_false,pure_bind] at rest
      exact single simple args rest
    have g : (!b.params.isEmpty) := by simpa using simple
    simp only [g,if_true,bind_pure] at rest
    exact family simple (allows simple).2 rest
  · rename_i public_
    have simple : b.params = [] := by
      by_cases h : b.params = []
      · exact h
      exact (public_ (Option.isSome_iff_ne_none.mpr (allows h).1)).elim
    exact ⟨fun h => (public_ h).elim,single simple args hit⟩

end ViveProofs.Packages.Resolution
