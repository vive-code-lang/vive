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

def memo (names : List String) (f : Names permit) : Names permit :=
  let table := Std.DHashMap.ofList (β := fun n => Thunk (Result (PLift (permit n))))
    (names.map fun n => ⟨n,Thunk.mk (fun _ => f n)⟩)
  fun n => match table.get? n with
    | some result => result.get
    | none => f n

private def one (p : Program) (safe : String → Prop) (ok : Names (AllowsCall p safe)) (name : String) :
    Result (PLift (Settled p safe name)) := do
  match h : p.scripts name with
  | none => throw s!"missing lexical protocol for '{name}'"
  | some s =>
    let ⟨proof⟩ ← (analyze decideHeader ok (p.contracts name) s).mapError fun why => s!"{name}: {why}"
    return ⟨settled (body := s.protocol (p.contracts name)) (by simp [Program.plan,h]) (proof none)⟩

def hierarchy (p : Program) (keys : List String) (suppliers : Names safe) : Nat → Names (Settled p safe)
  | 0 => fun name => .error s!"call depth exhausted at '{name}'"
  | depth+1 =>
    let prior := Thunk.mk fun _ => hierarchy p keys suppliers depth
    memo keys <| one p safe fun name => do
      match own : p.definition name with
      | none =>
        let ⟨ok⟩ ← suppliers name
        return ⟨(by simp [own]),fun _ => ok⟩
      | some _ =>
        let ⟨ok⟩ ← prior.get name
        return ⟨fun _ => ok,(by simp [own])⟩

def check (p : Program) (keys : List String) (suppliers : Names safe) :=
  hierarchy p keys suppliers (keys.length+1)

def intrinsic (p : Program) (keys : List String) := check p keys (safe := fun _ => True) (fun _ => .ok ⟨True.intro⟩)

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination
