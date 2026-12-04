-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Knowledge

/-!
# Checking role profiles through a lexical protocol

Each selected test and reply extends the evidence for its
continuation. At a recurrent phase the first visit establishes
a profile for its captured values. Every backedge reestablishes
the same profile. Induction over a finite lexical query covers
any number of visits.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results

open Core.Reference (Value Slots)
open Marked (Tape Atom Test Exchange Protocol Target Observation)
open Lexical (Domain)
open Exact (Signature Contracts)

def Impossible (k : Knowledge) := ∀ owner env, k.proves owner env → False

inductive Safe (sigs : Contracts) (rules : Rules) (name : String) :
    Option (Profile Place) → Knowledge → Protocol → Prop where
  | free : Safe sigs rules name loop k .free
  | unsupported : Safe sigs rules name loop k (.unsupported why)
  | absent (no : Impossible k) : Safe sigs rules name loop k plan
  | returns (valid : Entails k (lane (Exact.outputs (sigs name) bit bs)) ((rules name).output bit)) :
      Safe sigs rules name loop k (.returns bit bs)
  | call (args : Entails k (lane (Exact.inputs sigs target bs)) (rules.request target))
      (next : ∀ b, Safe sigs rules name loop (k.after (rules.reply target b)) (cont b)) :
      Safe sigs rules name loop k (.call target bs cont)
  | test (next : ∀ b, Safe sigs rules name loop (k.test pred b) (cont b)) :
      Safe sigs rules name loop k (.test pred cont)
  | enter {xs : Marked.SavedInputs} (enter : Entails k (slot xs.values) bindings)
      (next : Safe sigs rules name (some bindings) (Knowledge.initial bindings) (Exact.round xs resume)) :
      Safe sigs rules name loop k (.enter xs resume)
  | again (carry : Entails k (slot (Exact.nextBindings bs)) bindings) : Safe sigs rules name (some bindings) k (.again bs)

inductive Loop (sigs : Contracts) (rules : Rules) (name : String) : Option (Profile Place) → Option Protocol → Prop where
  | none : Loop sigs rules name none none
  | body (checked : Safe sigs rules name (some bindings) (Knowledge.initial bindings) plan) :
      Loop sigs rules name (some bindings) (some plan)

variable {rules : Rules} {sigs : Contracts}

theorem query (seen : Exact.Seeks sigs (sigs name) hold env plan history point)
    (ok : Safe sigs rules name turn k plan) (again : Loop sigs rules name turn hold)
    (here : Evidence k owner env) (replies : Prior rules owner history) : rules.accept owner name point := by
  induction seen generalizing k turn with
  | returns =>
    cases ok with
    | absent no => exact (no _ _ here.now).elim
    | returns valid => exact valid.output here
  | request =>
    cases ok with
    | absent no => exact (no _ _ here.now).elim
    | call valid _ => exact valid.output here
  | call target _ ih =>
    cases ok with
    | absent no => exact (no _ _ here.now).elim
    | call _ next =>
      obtain ⟨response,later⟩ := List.forall_mem_cons.mp replies
      unfold Replied at response
      rw [target] at response
      exact ih (next _) again (here.after response) later
  | test chosen _ ih =>
    cases ok with
    | absent no => exact (no _ _ here.now).elim
    | test next => exact ih (next _) again (here.test chosen) replies
  | enter _ ih =>
    cases ok with
    | absent no => exact (no _ _ here.now).elim
    | enter carry next => exact ih next (.body next) (carry.loop here) replies
  | again _ ih =>
    cases ok with
    | absent no => exact (no _ _ here.now).elim
    | again carry =>
      cases again with
      | body next => exact ih next (.body next) (carry.loop here) replies

def Ready (p : Exact.Program) (rules : Rules) (name : String) :=
  ∀ plan, p.plan name = some plan → Safe p.contracts rules name none (Knowledge.initial (rules name).input) plan

theorem Ready.at_ (proof : Ready p rules name) : At p rules name := by
  intro owner args hist point ⟨plan,hit,query_⟩ input replies
  exact query query_ (proof plan hit) .none (initial input) replies

end Vive.Compiler.Correspondence.Lexical.Owned.Results
