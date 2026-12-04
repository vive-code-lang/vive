-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Configuration.Decimal

/-!
# Interpreter for the parsed native argument loop

The runtime begins at argv[1]. A recognized Boolean switch consumes
one argument. The identity selector consumes three and can appear
only once. A malformed or unrecognized option rejects the launch.
-/
namespace Vive.C.Service.Runtime.Configuration

open Vive.Runtime.Service (RunOptions)

def Kernel.loop (k : Kernel) (s : State) : List String → Option State
  | [] => some s
  | name::rest => match k.flags.lookup name with
    | some set => k.loop (s.put set) rest
    | none =>
      if name ≠ k.denial || s.denyIdentity then none
      else match rest with
      | bank::epoch::more => do
        let b ← k.decimal.parse bank
        let e ← k.decimal.parse epoch
        k.loop (s.deny b e) more
      | _ => none

def Kernel.run (k : Kernel) (before : State) (args : List String) :=
  k.loop (k.reset before) args

@[simp] theorem hasIdentity (s : State) : s.view.deny.isSome = s.denyIdentity := by
  cases h : s.denyIdentity <;> simp [State.view,h]

private theorem denial (s : State) :
    Kernel.standard.loop s ("--deny"::bank::epoch::xs) =
      (if s.denyIdentity then none else do
        let b ← Decimal.standard.parse bank
        let e ← Decimal.standard.parse epoch
        Kernel.standard.loop (s.deny b e) xs) := by
  rw [Kernel.loop]
  rfl

theorem corresponds (s : State) (args : List String) :
    (Kernel.standard.loop s args).map State.view = (RunOptions.parse s.view args).toOption := by
  generalize eq : s.view = cfg
  induction cfg,args using Vive.Runtime.Service.RunOptions.parse.induct generalizing s with
  | case1 => cases eq; rfl
  | case2 _ _ ih => subst_vars; exact ih (s.put (.failAll,true)) rfl
  | case3 _ _ ih => subst_vars; exact ih (s.put (.branch,false)) rfl
  | case4 _ _ ih => subst_vars; exact ih (s.put (.cancel,true)) rfl
  | case5 _ _ ih => subst_vars; exact ih (s.put (.deliver,false)) rfl
  | case6 _ _ ih => subst_vars; exact ih (s.put (.ack,false)) rfl
  | case7 _ _ ih => subst_vars; exact ih (s.put (.channelIO,false)) rfl
  | case8 _ _ _ _ yes _ =>
    subst_vars
    rw [hasIdentity] at yes
    simp [denial,RunOptions.parse,yes]
    rfl
  | case9 _ bank epoch tail no ih =>
    subst_vars
    rw [hasIdentity] at no
    rw [denial,RunOptions.parse]
    simp only [hasIdentity,no,Bool.false_eq_true,if_false,Decimal.parse,interpreted]
    cases b : bank.toNat? <;> cases e : epoch.toNat? <;> try rfl
    case some.none x =>
      by_cases ok : x < 2^64 <;> simp_all <;> rfl
    case some.some x y =>
      by_cases bx : x < 2^64 <;> by_cases ey : y < 2^64 <;>
        simp only [bind,Option.bind,Except.bind,bx,ey,decide_true,decide_false,if_true,if_false] <;> try rfl
      exact ih x y _ (by simp [State.deny,State.view,bounded _ bx,bounded _ ey])
  | case10 cfg name tail a b c d e f g =>
    subst cfg
    have none_ : Kernel.standard.flags.lookup name = none := by
      have no {x : String} (h : name ≠ x) : (name == x) = false := by simp [h]
      simp only [Kernel.standard,List.lookup,no a,no b,no c,no d,no e,no f]
    rw [RunOptions.parse] <;> try assumption
    cases tail with
    | nil => simp [Kernel.loop,none_]; rfl
    | cons bank tail =>
      cases tail with
      | nil => simp [Kernel.loop,none_]; rfl
      | cons epoch rest =>
        have other : name ≠ Kernel.standard.denial := fun h => g bank epoch rest h rfl
        simp [Kernel.loop,none_,other]
        rfl

theorem configured (s : State) (args : List String) :
    (Kernel.standard.run s args).map State.view = (RunOptions.parse {} args).toOption :=
  corresponds (Kernel.standard.reset s) args

end Vive.C.Service.Runtime.Configuration
