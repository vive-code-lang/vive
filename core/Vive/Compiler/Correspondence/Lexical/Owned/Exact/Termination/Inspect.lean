-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination.Phase
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Solver

/-!
# Checking a source phase

Each test carries the comparisons established earlier in the
current phase. Its selected branch is checked once when the
answer is determined. Each call inspects the permitted outcome
bits, with arbitrary returned slots. A backedge invokes the
phase's own transfer obligation.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination

open Core Reference Marked Paths
open Vive.Analysis (Infinite)

open Owned.Results (Knowledge Evidence Permits)

abbrev Names (permit : String → Prop) := (key : String) → Result (PLift (permit key))
abbrev Seen (now : Knowledge) (env : Tape) := Evidence now (fun _ _ => True) env

def empty_ := Knowledge.initial []

theorem fresh (args : Slots) : Seen empty_ ⟨args,[]⟩ :=
  Owned.Results.initial (fun _ h => by cases h)

abbrev At (now : Knowledge) (p : Tape → Prop) := ∀ {env}, Seen now env → p env
abbrev Claim (permit : String → Prop) (back : Back) (now : Knowledge) (plan : Protocol) :=
  At now fun env => Phase permit back env plan

abbrev Check (permit : String → Prop) (back : Back) (now : Knowledge) (plan : Protocol) :=
  Result (PLift (Claim permit back now plan))

abbrev Transfer (back : Back) := (now : Knowledge) → (bs : List Binding) →
  Result (PLift (At now (fun env => back env.initial (capture env (nextBindings bs)))))

abbrev UniformCheck (permit : String → Prop) (plan : Protocol) := Result (PLift (Uniform permit plan))

def target (check : Names permit) : (t : Target) → Result (PLift (AcceptsName permit t))
  | .procedure n => check n
  | .release | .textEq | .item _ => .ok ⟨True.intro⟩

def both {p : Bool → Prop} (f : (b : Bool) → Result (PLift (p b))) : Result (PLift (∀ b, p b)) := do
  let ⟨yes⟩ ← f true
  let ⟨no⟩ ← f false
  return ⟨by intro b; cases b <;> assumption⟩

private def selected (now : Knowledge) (t : Test) {p : Bool → Prop} (f : (b : Bool) → Result (PLift (p b))) :
    Result (PLift (∀ b, Owned.Results.Possible now t b → p b)) := do
  match pred : Owned.Results.predicted now t with
  | some b =>
    let ⟨ok⟩ ← f b
    return ⟨by intro _ possible; rw [possible.agrees pred]; exact ok⟩
  | none =>
    let ⟨ok⟩ ← both f
    return ⟨fun b _ => ok b⟩

private def branches (t : Target) {p : Bool → Prop} (f : (b : Bool) → Result (PLift (p b))) :
    Result (PLift (∀ b, Permits t b → p b)) := do
  if h : t = .release then
    let ⟨ok⟩ ← f true
    return ⟨by intro b permits; rw [permits h]; exact ok⟩
  let ⟨ok⟩ ← both f
  return ⟨fun b _ => ok b⟩

abbrev Attempt (permit : String → Prop) (body : Protocol) := (back : Back) → Transfer back → Check permit back empty_ body
abbrev Header (permit : String → Prop) := (width : Nat) → (body : Protocol) → Attempt permit body → UniformCheck permit body

def inspect (header : Header permit) (names : Names permit) (back : Back) (advance : Transfer back) (now : Knowledge)
    (plan : Protocol) : Check permit back now plan := do
  match plan with
  | .free => return ⟨fun _ => .free⟩
  | .unsupported _ => return ⟨fun _ => .unsupported⟩
  | .returns .. => return ⟨fun _ => .returns⟩
  | .call t _ k =>
    let ⟨permit⟩ ← target names t
    let ⟨next⟩ ← branches t fun b => inspect header names back advance (now.after []) (k b)
    return ⟨fun seen => .call permit (fun r ok => next r.ok ok (seen.after (fun _ h => by cases h)))⟩
  | .test t k =>
    let ⟨next⟩ ← selected now t fun b => inspect header names back advance (now.test t b) (k b)
    return ⟨fun seen => .test (fun b bit => next b ⟨_,_,seen.now,bit⟩ (seen.test bit))⟩
  | .enter xs k =>
    let body := k (homes xs.values.length)
    let ⟨start⟩ ← header xs.values.length body (fun cond carry => inspect header names cond carry empty_ body)
    return ⟨fun _ => .enter (start _)⟩
  | .again bs =>
    let ⟨next⟩ ← advance now bs
    return ⟨fun seen => .again (next seen)⟩

def refuse : Transfer never := fun _ _ => .error "backedge"

def singular : Header permit := fun _ _ attempt => do
  let ⟨phase⟩ ← attempt never refuse
  return ⟨fun args => (phase (fresh args)).done⟩

abbrev Entry (permit : String → Prop) (plan : Protocol) := ∀ loop args, Visits permit loop ⟨args,[]⟩ plan
abbrev Answer (permit : String → Prop) (plan : Protocol) := Result (PLift (Entry permit plan))

def worker (header : Header permit) (names : Names permit) (plan : Protocol) : Answer permit plan := do
  let ⟨phase⟩ ← inspect header names never refuse empty_ plan
  return ⟨fun _ args => (phase (fresh args)).done⟩

private def parts (header : Header permit) (names : Names permit) (width : Nat) :
    (ps : List Protocol) → Answer permit (Joins.sequence width ps)
  | [] => .ok ⟨fun _ _ => .unsupported⟩
  | [last] => worker header names last
  | first :: second :: later => do
    let ⟨left⟩ ← inspect header names (fun _ _ => True) (fun _ _ => .ok ⟨fun _ => True.intro⟩) empty_ first
    let ⟨right⟩ ← parts header names width (second :: later)
    return ⟨fun _ args => (left (fresh args)).join (right _)⟩

def analyze (header : Header permit) (names : Names permit) (sig : Signature) (scripts : Scripts) :
    Answer permit (scripts.protocol sig) :=
  match scripts with
  | .body plan => worker header names plan
  | .series _ ps => parts header names sig.first ps

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination
