-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Steps
import Vive.Core.Reference.Refusal

/-!
# An acyclic supplier certificate

Within one activation the verifier traverses the successors
of each instruction from the entry. Results at shared joins
are cached. A call may descend to a previously normalized
activation or resume at its ordinary outcome. The proof
allows arbitrary native responses and every initial store.
-/
namespace ViveProofs.Ownership.Termination
open Vive.Core Reference

abbrev Names (permit : String → Prop) := (key : String) → Result (PLift (permit key))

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

def edges (q : CheckedProc) (pc : Nat) := (q.code[pc]?.map Instr.successors).getD []

private theorem successors_call (name ts args ws y n) :
    Instr.successors (.step (.call name ts args ws) y n) = [y,n] := rfl

theorem Turn.present (step : Turn g q i s j t) : j ∈ edges q i := by
  cases step with
  | jump site => simp [edges,site,Instr.successors,Instr.edges]
  | op site ran =>
    rcases runOp_outcome ran with yes | both
    · simp [edges,site,Instr.successors,Instr.edges,yes]
    · rename_i out
      cases b : out.ok <;> simp [edges,site,Instr.successors,Instr.edges,both,b]
  | refused site _ => simp [edges,site,successors_call]
  | reply site _ _ =>
    rename_i bit pre got
    cases bit <;> simp [edges,site,successors_call]

def call? (q : CheckedProc) (i : Nat) : Option String :=
  match (q.code[i]? : Option Instr) with
  | some (.step (.call name ..) ..) => some name
  | _ => none

theorem Invokes.target (used : Invokes q i name) : call? q i = some name := by
  obtain ⟨_,_,_,_,_,site⟩ := used
  simp [call?,site]

def called (check : Names (Quiet g)) (q : CheckedProc) (pc : Nat) : Result (PLift (Children g q pc)) := do
  match known : call? q pc with
  | none => return ⟨fun _ used => by have := used.target; rw [known] at this; contradiction⟩
  | some name =>
    let ⟨ok⟩ ← check name
    return ⟨by intro n used; cases Option.some.inj (used.target.symm.trans known); exact ok⟩

def All (g : Checked) (q : CheckedProc) (ps : List Nat) := ∀ i ∈ ps, Stable g q i

theorem closure (names : Children g q pc) (sites : All g q (edges q pc)) : Stable g q pc :=
  fun _ => stops names (fun step => sites _ step.present _)

abbrev Cache (g : Checked) (q : CheckedProc) := Std.DHashMap Nat (fun i => PLift (Stable g q i))
abbrev Try (g : Checked) (q : CheckedProc) := StateT (Cache g q) Result
abbrev Sites (g : Checked) (q : CheckedProc) := (pc : Nat) → Try g q (PLift (Stable g q pc))

def each (site : Sites g q) : (ps : List Nat) → Try g q (PLift (All g q ps))
  | [] => pure ⟨by simp [All]⟩
  | pc :: more => do
    let ⟨next⟩ ← site pc
    let ⟨rest⟩ ← each site more
    return ⟨List.forall_mem_cons.mpr ⟨next,rest⟩⟩

def graph (names : Names (Quiet g)) (q : CheckedProc) : Nat → Sites g q
  | 0 => fun pc => throw s!"{q.decl.name}: possible cycle at PC {pc}"
  | d+1 => fun pc => do
    if let some ok := (← get).get? pc then return ok
    let ⟨calls⟩ ← called names q pc
    let ⟨steps⟩ ← each (graph names q d) (edges q pc)
    let ok := PLift.up (closure calls steps)
    modify (·.insert pc ok)
    return ok

abbrev Rule (g : Checked) := (names : Names (Quiet g)) → (q : CheckedProc) → Result (PLift (Stable g q 0))

def acyclic : Rule g := fun names q => (graph names q (q.code.size+1) 0).run' {}

def supplied (g : Checked) (rule : Rule g := acyclic) : Names (Quiet g) :=
  let keys := g.procs.map (·.decl.name)
  let base : Names (Quiet g) := fun n => .error s!"{n}: possible recursive supply"
  let step : Names (Quiet g) → Names (Quiet g) := fun lower n => do
    match found : Machine.findProc g n with
    | .error _ => return ⟨by rintro _ _ _ _ _ _ ⟨_,hit,_⟩; simp [found] at hit⟩
    | .ok q =>
      if native : q.decl.nativeLeaf.isSome then
        return ⟨by
          rintro _ _ _ _ _ _ ⟨_,hit,local_,_⟩
          cases Except.ok.inj (hit.symm.trans found)
          rw [native] at local_
          contradiction⟩
      let ⟨ok⟩ ← rule lower q
      return ⟨stable found ok⟩
  (Level.hierarchy keys ⟨base⟩ step (keys.length+1)).read

end ViveProofs.Ownership.Termination
