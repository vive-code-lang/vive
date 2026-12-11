-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination.Counted

/-!
# Checking a finite call hierarchy

Each level admits retained callees proved at a previous level
and opaque names admitted by the supplier check. The list of
names bounds the search depth and caches results shared by
several calls. The proof applies to all input values and host
states under any partial supply.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination

open Core Reference Marked Paths
open Vive.Analysis (Infinite)

/-- One level of a bounded search. Keep the dependent lookup in a
    value so repeated calls use the same table of lazy results. -/
structure Level (α : String → Type) where
  read : (n : String) → α n

def Level.memo (names : List String) (f : (n : String) → α n) : Level α :=
  let table := Std.DHashMap.ofList (β := fun n => Thunk (α n))
    (names.map fun n => ⟨n,Thunk.mk (fun _ => f n)⟩)
  ⟨fun n => match table.get? n with
    | some result => result.get
    | none => f n⟩

/-- Delay construction of the preceding level until a callee is requested. -/
@[noinline] private def previous (prior : Thunk (Level α)) (n : String) : α n :=
  prior.get.read n

/-- Cache separately at each remaining depth. The same callee may be
    admissible at one depth and exhaust the search at another. -/
def Level.hierarchy (keys : List String) (base : Level α)
    (step : ((n : String) → α n) → (n : String) → α n) : Nat → Level α
  | 0 => base
  | depth+1 =>
    let prior := Thunk.mk fun _ => Level.hierarchy keys base step depth
    Level.memo keys (step (previous prior))

private def one (p : Program) (safe : String → Prop) (law : Law) (header : Header (rules p safe law))
    (ok : Names (AllowsCall p safe law)) (name : String) :
    Result (PLift (FiniteUsing p safe law name)) := do
  match h : p.scripts name with
  | none => throw s!"missing lexical protocol for '{name}'"
  | some s =>
    let ⟨proof⟩ ← (analyze header ok (p.contracts name) s).mapError fun why => s!"{name}: {why}"
    return ⟨finiteUsing (body := s.protocol (p.contracts name)) (by simp [Program.plan,h]) (proof none)⟩

def under (p : Program) (keys : List String) (suppliers : Names safe) (law : Law)
    (header : Header (rules p safe law)) : Names (FiniteUsing p safe law) :=
  let base : Names (FiniteUsing p safe law) := fun name => .error s!"call depth exhausted at '{name}'"
  let step := fun (prior : Names (FiniteUsing p safe law)) => one p safe law header fun name => do
    match own : p.definition name with
    | none =>
      let ⟨ok⟩ ← suppliers name
      return ⟨(by simp [own]),fun _ => ok⟩
    | some _ =>
      let ⟨ok⟩ ← prior name
      return ⟨fun _ => ok,(by simp [own])⟩
  (Level.hierarchy keys ⟨base⟩ step (keys.length+1)).read

def check (p : Program) (keys : List String) (suppliers : Names safe) : Names (Settled p safe) :=
  let options := under p keys suppliers anyReply decideHeader
  fun n => (options n).map (fun ⟨ok⟩ => ⟨ok.settled⟩)

def intrinsic (p : Program) (keys : List String) := check p keys (safe := fun _ => True) (fun _ => .ok ⟨True.intro⟩)

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination
