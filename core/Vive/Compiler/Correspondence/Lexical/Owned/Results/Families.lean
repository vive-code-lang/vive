-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Root

/-!
# Checking a family of declared result profiles

An invocation may depend on the result profile of another
retained declaration. The table checks their protocols under
the same contracts. An omitted retained name has an unconstrained
result. Opaque replies use a separate supplier contract.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results

open Core.Reference (Value Slots)
open Marked (Tape Atom Test Exchange Protocol Target Observation)
open Lexical (Domain)
open Exact (Signature Contracts)

open Core (Result)

def register (p : Exact.Program) (names : List String) (rules provider : Rules) : Rules :=
  fun key => if (p.definition key).isSome then (if key ∈ names then rules key else empty) else provider key

private theorem given {rules : Rules} (h : Supplied p supply provider owner) :
    Supplied p supply (register p names rules provider) owner := by
  intro key args m k b out n next none_ input run
  have same : register p names rules provider key = provider key := by simp [register,none_]
  simpa [Rules.after,same] using h none_ (by simpa [Rules.before,same] using input) run

private theorem absent {p : Exact.Program} (h : p.definition key = none) : At p rules key := by
  rintro _ _ _ _ ⟨_,hit,_⟩
  simp [Exact.Program.plan,Exact.Program.scripts,h] at hit

private def probes (p : Exact.Program) (rules : Rules) :
    (names : List String) → Result (PLift (∀ n ∈ names, Ready p rules n))
  | [] => .ok ⟨by simp⟩
  | n :: ns => do
    let proof ← (inspect p rules n).mapError (n ++ ": " ++ ·)
    let rest ← probes p rules ns
    return ⟨List.forall_mem_cons.mpr ⟨proof.down,rest.down⟩⟩

def checkFamily (p : Exact.Program) (names : List String) (rules provider : Rules) :
    Result (PLift (Valid p (register p names rules provider))) := do
  let proved ← probes p (register p names rules provider) names
  return ⟨by
    intro key
    by_cases h : key ∈ names
    · exact .inl (proved.down key h).at_
    cases d : p.definition key
    · exact .inl (absent d)
    · right
      intro θ bit out
      simp [register,d,h,Rules.after,empty,Agrees,Profile.holds]⟩

theorem family_post (ok : Valid p (register p names rules provider)) (inside : name ∈ names) (retained : (p.definition name).isSome) :
    Verified p name (rules name) provider := by
  intro σ supply xs m h b out n k own provider_ input run
  have same : register p names rules provider name = rules name := by simp [register,inside,retained]
  have arg : (register p names rules provider).before own name xs := by simpa [Rules.before,same]
  have all : Supplied p supply (register p names rules provider) own := given (supply := supply) provider_
  simpa [Rules.after,same] using ok.produces (supply := supply) all arg run

def proveFamily (p : Exact.Program) (name : String) (spec : Contract) (retained : (p.definition name).isSome)
    (names : List String) (rules provider : Rules) : Result (PLift (Verified p name spec provider)) := do
  let table := fun key => if key = name then spec else rules key
  let others := names.filter (· != name)
  let ⟨valid⟩ ← checkFamily p (name :: others) table provider
  have verified : Verified p name (table name) provider := family_post valid (.head others) retained
  return ⟨by rw [show table name = spec from if_pos rfl] at verified; exact verified⟩

private def callees (src : Expression.Source) :=
  src.fn.exprs.toList.filterMap fun (_,expr) => do
    let some (.procedure name) := expr.call | none
    if let some plan := src.providers[name]? then src.resolve plan.callee else src.names[name]?

def dependents (p : Exact.Program) (names : List String) (name : String) := Id.run do
  let declared := Std.HashSet.ofList names
  let mut seen : Std.HashSet String := {name}
  let mut todo := [name]
  for _ in [0:names.length+1] do
    let key :: tail := todo | break
    todo := tail
    let some src := p.source key | continue
    for child in callees src do
      if declared.contains child && !seen.contains child then
        seen := seen.insert child
        todo := child :: todo
  return seen.toList

def declarations (p : Exact.Program) (names : List String) (typed : Bool) : Std.HashMap String Contract :=
  names.foldl (fun m key =>
    match p.source key with
    | none => m
    | some src => match header p.records src with
      | .ok head => m.insert key (head.spec typed)
      | .error _ => m) {}

def family (p : Exact.Program) (names : List String) (name : String) (provider : Rules := unrestricted) : Result (Certificate p name provider) :=
  match hit : p.source name with
  | none => .error "missing lexical value definition"
  | some src => do
    let head ← header p.records src
    let use (typed : Bool) : Result (Certificate p name provider) := do
      let table := declarations p (dependents p names name) typed
      let ⟨valid⟩ ← proveFamily p name (head.spec typed) (p.value (by simp [hit])) table.keys (table.getD · empty) provider
      return ⟨src,hit,head,typed,valid⟩
    match use false with | .ok c => return c | .error _ => use true

def certify (p : Exact.Program) (names : List String) (name : String) : Result (Certificate p name) :=
  match readRoot p name with
  | .ok proof => .ok proof
  | .error _ => family p names name

end Vive.Compiler.Correspondence.Lexical.Owned.Results
