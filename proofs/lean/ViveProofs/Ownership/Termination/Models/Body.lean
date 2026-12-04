-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Models.Claims

/-!
# A checked representation profile within one lexical invocation

Earlier replies have the promised profiles of their callees.
Every prepared request therefore has its required inputs.
Returning from the invocation establishes its output profile.
Following a still-pending call enters a checked child with
its own input premises. No reached opaque request can diverge.
-/
namespace ViveProofs.Ownership.Termination.Models
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical.Owned
open ViveProofs.Expressions.Resources (Meaning)
open Results (Nominal Contract Profile Place Agrees)
open Ownership.Divergence (Busy)
open Exact.Paths (Walk Move Focus Outside)

variable {src : Meaning} {owner : Nominal}

open Vive.Compiler.Correspondence.Marked (Exchange)

abbrev Methods (src : Meaning) (owner : Nominal) := (n : String) → Summary src owner n

def Methods.rules (table : Methods src owner) : Results.Rules := fun n => (table n).contract

def Reads (table : Methods src owner) (name : String) (pre : Shape) :=
  ∀ {args prior point}, src.program.Next name args prior point → Agrees pre owner args →
    Results.Prior table.rules owner prior → table.rules.accept owner name point

variable {table : Methods src owner}

theorem Reads.asked (r : Reads table name pre) (ask : src.program.Next name args history (.request (.procedure n) xs))
    (init : Agrees pre owner args) (old : Results.Prior table.rules owner history) :
    Input src owner n (table n).contract.input xs :=
  Input.request ask (r ask init old)

theorem Reads.replied (r : Reads table name pre) (init : Agrees pre owner args) (old : Results.Prior table.rules owner history)
    (ask : src.program.Next name args history (.request (.procedure n) xs))
    (response : Exact.Produces src.program (src.supply policy oracle) n xs m h bit out after_ k) :
    Results.Prior table.rules owner (history ++ [Exact.answer n xs bit out]) :=
  old.add ⟨(table n).valid.emits (r.asked ask init old) response,by simp [Results.Permits,Exact.answer]⟩

private theorem released : Results.Replied rules owner (.release x) :=
  Results.primitive (by simp [Exchange.release]) (by simp [Results.Permits,Exchange.release])

private theorem replaced (ran : Exchange.replace i x y = some r) : Results.Replied rules owner r := by
  have key := Exact.itemName ran
  exact Results.primitive (by simp [key]) (by simp [Results.Permits,key])

private theorem compared : Results.Replied rules owner (.textEq x y b) :=
  Results.primitive (by simp [Exchange.textEq]) (by simp [Results.Permits,Exchange.textEq])

theorem Reads.emits (ok : Reads table name pre) (owned : (src.program.definition name).isSome)
    (run : Exact.Runs src.program (src.supply policy oracle) name args history m h bit out n k)
    (init : Agrees pre owner args) (past : Results.Prior table.rules owner history) :
    Agrees ((table name).contract.output bit) owner out := by
  induction run with
  | external notOwn _ => simp [notOwn] at owned
  | done point => exact ok point init past
  | call ask child _ _ ih => exact ih ok owned init (ok.replied init past ask child)
  | release _ _ ih => exact ih ok owned init (past.add released)
  | item _ ran _ ih => exact ih ok owned init (past.add (replaced ran))
  | text _ _ _ ih => exact ih ok owned init (past.add compared)

theorem Reads.reach {f : Focus σ} (ok : Reads table f.name pre) (init : Agrees pre owner f.args)
    (past : Results.Prior table.rules owner f.prior) : Beyond src policy oracle f := by
  intro events dest path inf
  induction path with
  | here =>
    obtain ⟨n,_,ask,none,busy⟩ := inf
    exact (table n).valid.quiet none (ok.asked ask init past) policy oracle _ _ busy
  | cons step path ih =>
    cases step with
    | enter req own => exact (table _).valid.reached own (ok.asked req init past) path inf
    | call req child =>
      obtain ⟨run,_⟩ := child
      exact ih ok init (ok.replied init past req run) inf
    | release => exact ih ok init (past.add released) inf
    | item _ ran => exact ih ok init (past.add (replaced ran)) inf
    | text => exact ih ok init (past.add compared) inf

theorem Reads.claimed (ok : Reads table name pre) (owned : (src.program.definition name).isSome) :
    Claims src owner name ⟨pre,(table name).contract.output⟩ := by
  constructor
  · intro _ bad
    simp [bad] at owned
  · intro _ _ _ _ _ _ _ _ _ _ start run
    exact ok.emits owned run start.1 (by simp [Results.Prior])
  · intro σ policy oracle args m h _ start
    exact Reads.reach (f := .start name args m h) ok start.1 (by simp [Results.Prior,Focus.start])

def read (table : Methods src owner) (name : String) (pre : Shape) : Result (PLift (Reads table name pre)) := do
  match found : src.program.scripts name with
  | none => throw "missing lexical method"
  | some plan =>
    let ⟨ok⟩ ← Results.scripts src.program.contracts table.rules name (.initial pre) plan
    return ⟨by
      rintro _ _ _ ⟨_,lookup,path⟩ init past
      simp [Exact.Program.plan,found] at lookup
      cases lookup
      exact Results.query path ok .none (Results.initial init) past⟩

end ViveProofs.Ownership.Termination.Models
