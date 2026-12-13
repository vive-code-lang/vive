-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Semantics

/-! Connect an authored statement body to its initial symbolic state.
    Arguments are read in declaration order. -/
namespace ViveProofs.Expressions
open Vive.Compiler.Correspondence
open Vive.Core.Reference

/-- Read the argument at its declaration position. Successful name resolution
    and live word arguments make the default for missing names irrelevant. -/
def variables (c : Expression.Source) (args : Slots) : Variables := fun name =>
  match c.params.toList.zipIdx.reverse.find? (·.1.1 == name) with
  | some (_, i) => match args[i]! with
    | some (.word w) => w
    | _ => 0
  | none => 0

def initial (c : Expression.Source) : Expression.State :=
  { vars := Std.HashMap.ofList (c.params.toList.zipIdx.map fun ((n,_),i) => (n,Symbol.value 0 i)) }

private theorem lookup (entries : List ((String × Link.Place) × Nat))
    (m : Std.HashMap String Symbol) (name : String) :
    (m.insertMany (entries.map fun ((n,_),i) => (n,Symbol.value 0 i)))[name]? =
      (((entries.reverse.find? (·.1.1 == name)).map fun x => Symbol.value 0 x.2) <|> m[name]?) := by
  induction entries generalizing m with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,Std.HashMap.insertMany_cons,ih,Std.HashMap.getElem?_insert,
      List.reverse_cons,List.find?_append]
    cases xs.reverse.find? (·.1.1 == name) <;> by_cases h : x.1.1 = name <;> simp [h]

/-- The initial symbolic references agree with the declared argument words. -/
theorem parameterBindings (words : Words c.params.size args) :
    Binds (initial c) #[args] (variables c args) := by
  intro n sym found
  change ((∅ : Std.HashMap String Symbol).insertMany
    (c.params.toList.zipIdx.map fun ((name,_),i) => (name,Symbol.value 0 i)))[n]? = some sym at found
  rw [lookup] at found
  cases h : c.params.toList.zipIdx.reverse.find? (·.1.1 == n) with
  | none => simp [h] at found
  | some pair =>
    simp [h] at found
    subst sym
    obtain ⟨_,i⟩ := pair
    have inside := List.mem_reverse.mp (List.mem_of_find?_eq_some h)
    have bound : i < c.params.size := by simpa using List.snd_lt_of_mem_zipIdx inside
    obtain ⟨w,hword⟩ := words i bound
    simp [Arithmetic.Holds,Symbol.get,variables,h,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,hword]

theorem extract (accepted : Expression.meaning c = .ok meaning) :
    ∃ sym st, (Expression.statements c c.body).run (initial c) = .ok (sym,st) ∧
      meaning = ⟨st.actions.toList,sym⟩ := by
  obtain ⟨⟨sym,st⟩,done,eq⟩ := Vive.Core.Result.bind_ok accepted
  exact ⟨sym,st,done,(Except.ok.inj eq).symm⟩

end ViveProofs.Expressions
