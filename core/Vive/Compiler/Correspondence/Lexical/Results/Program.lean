-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Results.Block
import Vive.Compiler.Correspondence.Lexical.Borrowed.Effects

/-! Prove result domains on an entire lexical call family. A callee outside
    the family has unrestricted replies. The family proof is independent
    of physical lowering, memory policy, task grants and host state. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Results
open Core (Result)

abbrev Lookup := String → Option Borrowed.Definition

def promised (lookup : Lookup) (names : List String) (k : String) : Range :=
  if k ∈ names then (lookup k).elim .any (fun fn => .shape fn.decl.body.result) else .any

def replies (lookup : Lookup) (names : List String) (fn : Borrowed.Definition) : Replies
  | .procedure name _ => (fn.resolve name).elim .any (promised lookup names)
  | _ => .any

def Good (lookup : Lookup) (names : List String) (got : Borrowed.Behavior σ) :=
  ∀ {key args m out final}, got key args m out final → (promised lookup names key).accepts out

theorem Range.accepted : Range.any.accepts out := by cases out <;> trivial

private theorem Good.response {p : Borrowed.Program ch} (correct : Good p.find names f)
    (r : p.reply f fn env evt m s) : (replies p.find names fn evt.request).accepts evt.answer := by
  rcases evt with ⟨req,args,v⟩
  cases req <;> try exact Range.accepted
  obtain ⟨key,_,xs,sel,_,_,_,call⟩ := r
  simpa [replies,sel] using correct call

private theorem Good.trace {p : Borrowed.Program ch} (correct : Good p.find names f)
    (seen : Region.Trace (p.reply f fn env) m log s) : Accepted (replies p.find names fn) log := by
  induction seen with
  | nil => simp [Accepted]
  | cons h _ ih => exact List.forall_mem_cons.mpr ⟨Good.response correct h,ih⟩

structure Family (lookup : Lookup) (names : List String) : Prop where
  valid : ∀ {n f}, n ∈ names → lookup n = some f → TypedBody (replies lookup names f) f.decl.body

namespace Family
variable {ch : Borrowed.Channel} {p : Borrowed.Program ch} (h : Family p.find names)
include h

private theorem step (known : Good p.find names calls) : Good p.find names (p.activation calls) := by
  intro key xs m out final response
  obtain ⟨d,_,_,_,hit,_,run,trace⟩ := response
  by_cases selected : key ∈ names
  · have valid := TypedBody.yields (h.valid selected hit) (Good.trace known trace) run
    simp only [promised,if_pos selected,hit,Option.elim_some]
    exact valid
  · simp only [promised,if_neg selected]
    exact Range.accepted

theorem tree (n : Nat) : Good p.find names (p.tree n) := by
  induction n with
  | zero => intro _ _ _ _ _ run; contradiction
  | succ n ih => exact step h ih

theorem result (inside : name ∈ names) (found : p name = some d)
    (run : p.produces name args m (some ws) s) : d.decl.body.result.contains ws := by
  obtain ⟨n,done⟩ := run
  have good := tree h n done
  simpa only [promised,if_pos inside,found,Option.elim_some,Range.accepts,Range.fits] using good

end Family

private def member (lookup : Lookup) (names : List String) (key : String) :
    Result (PLift (∀ f, lookup key = some f → TypedBody (replies lookup names f) f.decl.body)) :=
  match lookup key with
  | none => .error s!"missing lexical body '{key}'"
  | some f => do
    let cert ← (procedure (replies lookup names f) f.decl.body).mapError fun why => s!"{key}: {why}"
    return ⟨fun _ h => by cases h; exact cert.down⟩

structure Group (lookup : Lookup) where
  names : List String
  checked : Family lookup names

private theorem proved {p : Prop} {check : Result (PLift p)} (yes : check.isOk) : p := by
  cases check
  · contradiction
  · rename_i proof; exact proof.down

/-- Retain declarations whose result proof closes over the same collection.
    Discarding a candidate removes its result assumption from subsequent checks. -/
def group (lookup : Lookup) (names : List String) : Group lookup :=
  let keep := fun k => (member lookup names k).isOk
  let next := names.filter keep
  if stable : next.length = names.length then
    let all := List.length_filter_eq_length_iff.mp stable
    ⟨names,⟨fun inside selected => proved (all _ inside) _ selected⟩⟩
  else group lookup next
termination_by names.length
decreasing_by
  have le : next.length ≤ names.length := List.length_filter_le keep names
  exact Nat.lt_of_le_of_ne le stable

structure Certificate (lookup : Lookup) (name : String) where
  group : Group lookup
  included : name ∈ group.names
  fn : Borrowed.Definition
  found : lookup name = some fn

def Group.root (g : Group lookup) (name : String) : Result (Certificate lookup name) :=
  if h : name ∈ g.names then
    match s : lookup name with
    | some fn => .ok ⟨g,h,fn,s⟩
    | none => .error s!"missing lexical body '{name}'"
  else do
    discard <| member lookup g.names name
    throw s!"missing lexical entry '{name}'"

theorem Certificate.domain {p : Borrowed.Program ch} (proof : Certificate p.find k)
    (h : p.produces k args mem (some values) final) : proof.fn.decl.body.result.contains values :=
  proof.group.checked.result proof.included proof.found h

end Results

end Vive.Compiler.Correspondence.Lexical
