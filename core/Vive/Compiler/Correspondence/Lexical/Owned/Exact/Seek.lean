-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Packet
import Vive.Compiler.Correspondence.Marked.Protocol

/-!
# The next lexical action

Each loop captures its bindings in lexical order. The round numbers
them from zero and restores their current values at a backedge.
Prior replies are read in order. A finite derivation can cross any
number of loop boundaries before producing a request or result.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

def received (env : Tape) (r : Exchange) := {env with calls := env.calls ++ [r]}

def homes (n : Nat) := (List.range n).map Placement.home

def capture (env : Tape) (xs : List Atom) := (xs.map (·.value env)).toArray

def nextBindings (bindings : List Binding) := bindings.map (·.value)

private theorem allHomes {is : List Nat} (checked : pin (is.map Placement.home) xs = some bs) :
    nextBindings bs = xs := by
  induction is generalizing xs bs with
  | nil => cases xs <;> simp_all [pin,nextBindings]
  | cons i is ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp only [List.map_cons,pin,Option.map_eq_some'] at checked
      obtain ⟨tail,hit,rfl⟩ := checked
      exact congrArg (List.cons x) (ih hit)

theorem canonical_handoff (checked : pin (homes width) xs = some bs) : nextBindings bs = xs := allHomes checked

def round (xs : SavedInputs) (k : List Placement → Protocol) := k (homes xs.values.length)

inductive Seeks (sigs : Contracts) (sig : Signature) :
    Option Protocol → Tape → Protocol → List Exchange → Observation → Prop where
  | returns : Seeks sigs sig loop env (.returns bit bs) [] (.returned bit ((outputs sig bit bs).values env))
  | request : Seeks sigs sig loop env (.call target bs k) [] (.request target ((inputs sigs target bs).values env))
  | call (target : reply.name = name) (more : Seeks sigs sig loop (received env reply) (k reply.ok) tail point) :
      Seeks sigs sig loop env (.call name bs k) (reply::tail) point
  | test {guard : Test} (pred : guard.value env = some bit) (more : Seeks sigs sig loop env (k bit) calls point) :
      Seeks sigs sig loop env (.test guard k) calls point
  | enter (more : Seeks sigs sig (some (round xs k)) ⟨capture env xs.values,[]⟩ (round xs k) calls point) :
      Seeks sigs sig loop env (.enter xs k) calls point
  | again (more : Seeks sigs sig (some hold) ⟨capture env (nextBindings bs),[]⟩ hold calls point) :
      Seeks sigs sig (some hold) env (.again bs) calls point

theorem Seeks.unique (left : Seeks sigs sig loop env plan calls x) (right : Seeks sigs sig loop env plan calls y) :
    x = y := by
  induction left generalizing y with
  | returns | request => cases right; rfl
  | test pred _ ih =>
    cases right with
    | test test sub =>
      cases Option.some.inj (pred.symm.trans test)
      exact ih sub
  | call _ _ ih | enter _ ih | again _ ih =>
    cases right
    apply ih; assumption

def asks (sigs : Contracts) (sig : Signature) (args : Slots) (plan : Protocol) (history : List Exchange) :=
  Seeks sigs sig none ⟨args,[]⟩ plan history

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
