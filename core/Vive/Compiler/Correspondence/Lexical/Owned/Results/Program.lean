-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Words
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Demands

/-!
# A source invocation preserves its declared profile

`Valid` checks each retained invocation at every public request
and return. The assumptions are its input profile and the earlier
public responses in direct order. Each requested retained helper
receives its input profile, and supplies its output profile by
the same theorem. Only opaque suppliers require an external
response premise.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results

open Core.Reference (Value Slots)
open Marked (Tape Atom Test Exchange Protocol Target Observation)
open Lexical (Domain)
open Exact (Signature Contracts)

structure Contract where
  input : Profile Place
  output : Bool → Profile Place

abbrev Rules := String → Contract

def Rules.before (rules : Rules) (owner : Nominal) (name : String) := Agrees (rules name).input owner

def Rules.after (rules : Rules) (owner : Nominal) (name : String) (ok : Bool) := Agrees ((rules name).output ok) owner

def Rules.request (rules : Rules) : Target → Profile Place
  | .procedure name => (rules name).input
  | _ => []

def Rules.reply (rules : Rules) (target : Target) (ok : Bool) : Profile Place :=
  match target with
  | .procedure name => (rules name).output ok
  | _ => []

def Rules.accept (rules : Rules) (owner : Nominal) (name : String) : Observation → Prop
  | .returned ok out => rules.after owner name ok out
  | .request t xs => Agrees (rules.request t) owner xs

def Permits (t : Target) (b : Bool) := t = .release → b = true

def Replied (rules : Rules) (owner : Nominal) (r : Exchange) :=
  Agrees (rules.reply r.name r.ok) owner r.returned ∧ Permits r.name r.ok

def Prior (rules : Rules) (owner : Nominal) (rs : List Exchange) := ∀ r ∈ rs, Replied rules owner r

theorem Prior.add (past : Prior rules owner history) (r : Replied rules owner reply) : Prior rules owner (history ++ [reply]) := by
  simp only [Prior,List.forall_mem_append,List.forall_mem_singleton]
  exact ⟨past,r⟩

theorem primitive {x : Exchange} (nonproc : ∀ n, x.name ≠ .procedure n) (allowed : Permits x.name x.ok) : Replied rules owner x := by
  refine ⟨?_,allowed⟩
  unfold Rules.reply
  split
  · rename_i n eq
    exact (nonproc n eq).elim
  · simp [Agrees,Profile.holds]

def At (p : Exact.Program) (rules : Rules) (name : String) :=
  ∀ owner xs history point, p.Next name xs history point →
    rules.before owner name xs → Prior rules owner history → rules.accept owner name point

def Valid (p : Exact.Program) (rules : Rules) :=
  ∀ name, At p rules name ∨ ∀ owner ok slots, rules.after owner name ok slots

def Supplied (p : Exact.Program) (supply : Supply σ) (rules : Rules) (owner : Nominal) :=
  ∀ {name args m h bit result n k}, p.definition name = none → rules.before owner name args →
    supply name args m h bit result n k → rules.after owner name bit result

theorem result (valid : Valid p rules) (given : Supplied p supply rules owner) (run : Exact.Runs p supply name args prior m h ok out n k)
    (inputs : rules.before owner name args) (history : Prior rules owner prior) : rules.after owner name ok out := by
  induction run with
  | external ext h => exact given ext inputs h
  | @done name _ _ _ _ _ _ here =>
    rcases valid name with proof | unconstrained
    · exact proof _ _ _ _ here inputs history
    · exact unconstrained _ _ _
  | @call name _ _ _ _ _ _ _ _ _ _ _ _ _ _ req _ _ ih tail =>
    rcases valid name with proof | unconstrained
    · have xs := proof _ _ _ _ req inputs history
      have response := ih xs (by simp [Prior])
      exact tail inputs (history.add ⟨response,by simp [Permits,Exact.answer]⟩)
    · exact unconstrained _ _ _
  | release _ _ ih => exact ih inputs (history.add (primitive (by simp [Exchange.release]) (by simp [Permits,Exchange.release])))
  | item _ step _ ih =>
    have key := Exact.itemName step
    exact ih inputs (history.add (primitive (by simp [key]) (by simp [Permits,key])))
  | text _ _ _ ih => exact ih inputs (history.add (primitive (by simp [Exchange.textEq]) (by simp [Permits,Exchange.textEq])))

theorem Valid.produces (valid : Valid p rules) (given : Supplied p supply rules owner) (inputs : rules.before owner name args)
    (run : Exact.Produces p supply name args m h ok out n k) : rules.after owner name ok out :=
  result valid given run inputs (by simp [Prior])

end Vive.Compiler.Correspondence.Lexical.Owned.Results
