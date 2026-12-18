-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Types.Intervals.Types
import ViveProofs.CoreSyntax.Types.AliasArguments

/-! A type constructor preserves representable intervals in its children, including when selecting a bound argument or instantiating a prepared alias. -/
namespace ViveProofs.CoreSyntax.Types.Intervals
open Vive.Core Result
open Arithmetic (Representable)

def Templates (scope : TypeScope) :=
  ∀ n ps t, scope.alias? n = some (ps,t) → Ranged t ∧ AliasArguments.Retains ps t
def Children (ts : List Ty) := ∀ t ∈ ts, Ranged t

private theorem Children.bind (h : Children ts) (ps : List String) : Bound (ps.zip ts) :=
  fun _ mem => h _ (List.of_mem_zip mem).2

private theorem atom (read : TypeExpr.builtinAtom n = some t) : Ranged t := by
  unfold TypeExpr.builtinAtom at read
  split at read
  · rw [IntRep.byName?_eq_map] at read
    obtain ⟨r,_,rfl⟩ := Option.map_eq_some.mp read
    exact .ofIntDomain (full r)
  · split at read <;> cases read <;> constructor

theorem constructor_ (aliases : Templates scope) (bound : Bound xs) (children : Children ts)
    (read : TypeScope.resolveApp scope xs n ts = .ok t) : Ranged t := by
  unfold TypeScope.resolveApp at read
  simp only [pure_bind] at read
  split at read
  · rename_i ty hit
    obtain ⟨_,_,eq⟩ := bind_ok read
    cases eq; exact bound.lookup hit
  generalize (if xs.isEmpty then n else TypeExpr.nominalKey n) = key at read
  split at read
  · obtain ⟨_,_,eq⟩ := bind_ok read
    cases eq; exact .host
  split at read
  · cases read; exact .packedBytes
  rename_i absent
  clear absent
  split at read
  · rename_i ty hit
    obtain ⟨_,_,eq⟩ := bind_ok read
    cases eq; exact atom hit
  split at read
  · split at read <;> try contradiction
    cases read
    cases children _ (.head _) with
    | array elem => exact .arrayPrefix elem
  split at read
  · rename_i make known
    split at read <;> try contradiction
    rename_i child
    have ranged := children _ (.head _)
    cases read
    unfold TypeExpr.builtinUnary at known
    split at known <;> cases known
    all_goals try (constructor; exact ranged)
    all_goals try (apply Ranged.named; simpa using ranged)
    cases child <;> try exact .slice ranged
    rename_i kind
    cases kind <;> first | exact .host | exact .slice ranged
  split at read
  · rename_i ps ty found
    obtain ⟨_,_,eq⟩ := bind_ok read
    have ok := (aliases key ps ty found).1
    split at eq <;> cases eq
    · exact ok
    exact ok.instantiate (children.bind ps)
  repeat' first | split at read | contradiction | obtain ⟨_,_,read⟩ := bind_ok read
  all_goals cases read; exact .named children

theorem resolveExpr (aliases : Templates scope) (bound : Bound xs) (syntax_ : Parsed node)
    (read : TypeScope.resolveExpr scope xs node = .ok t) : Ranged t := by
  induction syntax_ generalizing t with
  | integer h => rw [TypeScope.resolveExpr] at read; cases read; exact .ofIntDomain h
  | array _ ih =>
    rw [TypeScope.resolveExpr] at read
    obtain ⟨_,item,eq⟩ := bind_ok read
    cases eq; exact .array (ih item)
  | app _ ih =>
    rw [TypeScope.resolveExpr] at read
    split at read
    · cases read; exact .packedBytes
    obtain ⟨ts,each,apply_⟩ := bind_ok read
    refine constructor_ aliases bound ?_ apply_
    intro t hit
    obtain ⟨arg,mem,read⟩ := mapM_produced each hit
    exact ih arg mem read

theorem resolve (scope_ : Templates scope) (read : TypeScope.resolve scope params spelling = .ok t) : Ranged t := by
  obtain ⟨_,tree,read⟩ := bind_ok read
  exact resolveExpr scope_ (Bound.vars params) (parsed tree) read

end ViveProofs.CoreSyntax.Types.Intervals

