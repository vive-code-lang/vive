-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Types.Intervals.Construction

/-! Mutual fixed-point induction over the actual memoizing alias resolver. Each stored template retains its parameters. Intervals fit before and after substitution. -/
namespace ViveProofs.CoreSyntax.Types.Intervals
open Vive.Core Result
open Arithmetic (Representable)

open scoped Vive.Analysis.ResultOrder
open Lean.Order

private def spec₀ (P : α → Prop) (r : Result α) := ∀ x, r = .ok x → P x
private def spec₁ (P : α → β → Prop) (f : α → Result β) := ∀ a, spec₀ (P a) (f a)
private def spec₂ (P : α → β → γ → Prop) (f : α → β → Result γ) := ∀ a, spec₁ (P a) (f a)
private def spec₃ (P : α → β → γ → δ → Prop) (f : α → β → γ → Result δ) := ∀ a, spec₂ (P a) (f a)
private def spec₄ (P : α → β → γ → δ → ε → Prop) (f : α → β → γ → δ → Result ε) := ∀ a, spec₃ (P a) (f a)

private theorem adm₀ (P : α → Prop) : admissible (spec₀ P) := by
  apply admissible_flatOrder; intro _ bad; cases bad

private theorem adm₁ (P : α → β → Prop) : admissible (spec₁ P) :=
  admissible_pi_apply (fun a => spec₀ (P a)) (fun a => adm₀ (P a))
private theorem adm₂ (P : α → β → γ → Prop) : admissible (spec₂ P) :=
  admissible_pi_apply (fun a => spec₁ (P a)) (fun a => adm₁ (P a))
private theorem adm₃ (P : α → β → γ → δ → Prop) : admissible (spec₃ P) :=
  admissible_pi_apply (fun a => spec₂ (P a)) (fun a => adm₂ (P a))
private theorem adm₄ (P : α → β → γ → δ → ε → Prop) : admissible (spec₄ P) :=
  admissible_pi_apply (fun a => spec₃ (P a)) (fun a => adm₃ (P a))

def Target : AliasTarget → Prop
  | .expression rhs => Parsed rhs
  | .concrete ty => Ranged ty

def Definitions (defs : Std.HashMap String Alias) := ∀ (n:String) (a:Alias), defs[n]? = some a → Target a.rhs

private def visit (_ : Std.HashSet String) (scope : TypeScope) (a : Alias) (next : TypeScope) :=
  Target a.rhs → Templates scope → Templates next

private def body (_ : Std.HashSet String) (bound : List (String × Ty)) (e : TypeExpr) (scope : TypeScope) (out : Ty × TypeScope) :=
  Bound bound → Parsed e → Templates scope → Ranged out.1 ∧ Templates out.2

private def progress (xs : MProd TypeScope (Array Ty)) := Templates xs.1 ∧ Children xs.2.toList

theorem visited (defs : Definitions ds) (read : TypeScope.bindAliases.visit ds used scope a = .ok out)
    (syntax_ : Target a.rhs) (aliases : Templates scope) : Templates out := by
  refine (TypeScope.bindAliases.visit.fixpoint_induct ds (spec₃ visit) (spec₄ body) (adm₃ visit) (adm₄ body) ?_ ?_).1 used scope a out read syntax_ aliases
  · intro produce ih active scope alias out done parsed old
    simp only [pure_bind] at done
    split at done
    · cases done; exact old
    split at done <;> try contradiction
    cases rhs : alias.rhs <;> simp only [rhs,Target] at parsed done
    case' concrete t => skip
    case' expression =>
      obtain ⟨⟨t,after⟩,read,done⟩ := bind_ok done
      obtain ⟨parsed,old⟩ := ih _ _ _ _ _ read (Bound.vars _) parsed old
    all_goals
      cases missing : alias.params.find? (fun p => !t.anyTerm (· == .var p)) <;>
        simp only [missing] at done <;> try contradiction
      cases done
      intro name ps ty hit
      simp only [TypeScope.alias?,Std.HashMap.getElem?_insert] at hit
      split at hit
      · cases hit
        exact ⟨parsed, fun p mem => by simpa using List.find?_eq_none.mp missing p mem⟩
      exact old _ _ _ hit
  intro choose produce picked made active xs e scope out done bound syntax_ aliases
  cases syntax_
  case integer valid => cases done; exact ⟨.ofIntDomain valid,aliases⟩
  case array child =>
    obtain ⟨⟨ty,after⟩,read,eq⟩ := bind_ok done
    cases eq
    obtain ⟨fit,ok⟩ := made _ _ _ _ _ read bound child aliases
    exact ⟨.array fit,ok⟩
  case app args =>
    simp only [pure_bind] at done
    split at done
    · cases done; exact ⟨.packedBytes,aliases⟩
    obtain ⟨⟨sc,ts⟩,loop,done⟩ := bind_ok done
    obtain ⟨current,children⟩ := forIn_inv loop progress ⟨aliases,by simp [Children]⟩ (by
      rintro x mem ⟨prev,ts⟩ _ ⟨curr,seen⟩ ran
      obtain ⟨⟨v,next⟩,read,eq⟩ := bind_ok ran
      cases eq
      obtain ⟨ok,table⟩ := made _ _ _ _ _ read bound (args x mem) curr
      refine ⟨table,?_⟩
      intro u member
      rcases Array.mem_push.mp (Array.mem_toList.mp member) with old | rfl
      · exact seen u (Array.mem_toList.mpr old)
      exact ok)
    have finish {after : TypeScope} {name : String} (valid : Templates after) (done : (do return (← after.resolveApp xs name ts.toList,after)) = .ok out) :
        Ranged out.1 ∧ Templates out.2 := by
      obtain ⟨t,read,eq⟩ := bind_ok done
      cases eq
      exact ⟨constructor_ valid bound children read,valid⟩
    dsimp only at done
    split at done <;> try exact finish current done
    split at done <;> try exact finish current done
    rename_i a lookup
    obtain ⟨_,_,done⟩ := bind_ok done
    obtain ⟨after,read,done⟩ := bind_ok done
    exact finish (picked _ _ _ _ read (defs _ _ lookup) current) done

end ViveProofs.CoreSyntax.Types.Intervals

