-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Argument
import ViveProofs.Scheduling.Scope.Usage.Iteration

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

open Vive.Surface.Elaboration Vive.Surface.Elaboration.Calls
open Effects.Generation (Relates)
open scoped ViveProofs.Scheduling.Scope.Usage

@[usage_steps] theorem reserve_still (call arg roots type?) : Still (reserve call arg roots type?) keep := by
  unfold reserve
  preserve

private theorem context_ok (expected : Option Var) (next : Option Ty → Solve α)
    (ok : ∀ ctx, Checks paths (next ctx)) :
    Checks paths (match expected with | some v => typeOf v >>= next | none => pure none >>= next) := by
  cases expected with
  | some v => exact Checks.before (typeOf_still _) ok
  | none => exact ok none

@[local usage_steps] private theorem abort {k : α → Solve β} : Checks p (atSite s code msg >>= k) :=
  ⟨fun bad => by cases bad⟩

/-- Either argument reader leads to the same conversion steps. -/
private theorem choose_after {yes no : Solve α} {next : α → Solve β} [Decidable test]
    (left : Checks p yes) (right : Checks p no) (post : ∀ v, Still (next v)) :
    Checks p (if test then yes >>= next else no >>= next) :=
  Relates.choose (Checks.after left post) (Checks.after right post)

local macro "read_arg " val:ident plc:ident : tactic => `(tactic|
  repeat' first
    | with_reducible apply $val:ident
    | with_reducible apply $plc:ident
    | (with_reducible apply argument_checks <;> first | apply $val:ident | apply $plc:ident)
    | usage_step)

local macro "pairs " measure:term " with " val:ident plc:ident : tactic => `(tactic|
  (with_reducible apply Checks.after
   case post => preserve
   with_reducible apply paired $measure
   · simp_all [toStream_size]
   · intro x hx b a t h
     try simp only [id_eq] at h
     rw [h]
     read_arg $val $plc
   · intro x hx b a t h
     try simp only [id_eq] at h
     rw [h]
     yields))

theorem generate_checks {args : Array Expr}
    {value : (a : Expr) → a ∈ args → Option Var → Solve Var} {place_ : (a : Expr) → a ∈ args → Solve Var}
    (pv : ∀ a mem ctx, Checks (ofExpr a) (value a mem ctx)) (pp : ∀ a mem, Checks (ofExpr a) (place_ a mem)) :
    Checks (sequence (args.toList.map ofExpr)) (generate t args expected value place_) := by
  unfold generate
  simp only [bind_pure,pure_bind]
  with_reducible apply Checks.before Still.get
  intro q
  apply context_ok expected
  intro ctx
  let scope : Calls.Scope := ⟨q.env,q.binder?,q.templates,q.signatures⟩
  generalize (scope.select ctx t).val = found
  cases found <;> dsimp only
  case alternative result i =>
    split
    · exact abort
    pairs id with pv pp
  case record ty =>
    split
    · exact abort
    pairs id with pv pp
  case conversion ty =>
    by_cases len : args.size = 1
    · rw [dif_pos len,single args len]
      refine choose_after (pp _ _) (pv _ _ _) ?_
      preserve
    · rw [dif_neg len]; exact Checks.failed ..
  case template fn =>
    split
    · exact abort
    split
    · exact abort
    with_reducible apply Checks.before (fresh_still _)
    intro v
    with_reducible apply Checks.before (require_still _)
    intro _
    pairs id with pv pp
  case procedure fn =>
    unfold procedure
    split
    · exact abort
    simp only [pure_bind]
    pairs MProd.fst with pv pp
  case unknown =>
    repeat' first | with_reducible apply pv | usage_step
    all_goals
      with_reducible apply steps
      · read_arg pv pp
      · yields

end ViveProofs.Scheduling.Scope.Usage
