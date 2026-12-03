-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Supplied
import ViveProofs.Specification.Executable
import Vive.Core.Reference.Library.Execution

/-! Prove the effect of a library query once on its selected graph and
    transfer the result to its retained Surface definition. -/
namespace ViveProofs.Libraries
variable {o : Supplied.Origin} {s : Supplied.Snapshot o}
open Vive.Core Reference Vive.Compiler.Correspondence

structure Entry (s : Supplied.Snapshot o) (root : String) where
  translation : Supplied.Translation s root
  source : Expression.Source
  retained : translation.catalog root = .ok (some (.value source))
  proc : CheckedProc
  found : translation.selected.graph.findProc? root = some proc
  origin : proc.decl.origin = translation.input.root
  serial : translation.selected.graph.procs.any Capabilities.usesSchedule = false

def Entry.ofSelection (t : Supplied.Translation s root) : Result (Entry s root) := do
  let graph := t.selected.graph
  match retained : t.catalog root with
  | .ok (some (.value source)) =>
    match found : graph.findProc? root with
    | none => throw s!"missing selected library worker '{root}'"
    | some proc =>
      let same ← if h : proc.decl.origin = t.input.root then pure (PLift.up h)
        else throw s!"'{root}' belongs to a different source"
      if serial : graph.procs.any Capabilities.usesSchedule = false then
        return ⟨t,source,retained,proc,found,same.down,serial⟩
      else throw s!"'{root}' requires scheduled execution"
  | .error e => throw e
  | _ => throw s!"'{root}' has no retained Surface value definition"

def entry (s : Supplied.Snapshot o) (root : String) : Result (Entry s root) := do
  Entry.ofSelection (← Supplied.certify s root)

abbrev Entry.graph (e : Entry s root) := e.translation.selected.graph
abbrev Entry.meaning (e : Entry s root) := e.translation.selected.whole.meaning

/-- Check the roles of the resolved parameter and variant types independently
    of nominal names that can change during qualification. -/
inductive Kind where
  | word | span | byte | bytes | mutbytes | boolean | other
  deriving DecidableEq

def kind (types : Vive.Surface.TypeEnv) (ty : Vive.Surface.Ty) : Kind :=
  match ty with
  | .view .words => .span
  | .view .bytes => .bytes
  | .view .mutableBytes => .mutbytes
  | .named "Bool" => .boolean
  | _ => match types.domain ty with
    | some d =>
      if d.lower = 0 ∧ d.upper = 2^64-1 then .word
      else if d.lower = 0 ∧ d.upper = 255 then .byte
      else .other
    | none => .other

def Entry.arguments (e : Entry s root) :=
  e.source.fn.params.toList.map (fun (_,ty) => kind e.source.types ty)

def Entry.result (e : Entry s root) := kind e.source.types e.source.fn.result

def Entry.cases (e : Entry s root) :=
  (e.source.types.alternatives e.source.fn.result).toList.map fun (tag,xs) =>
    (tag, xs.toList.map (kind e.source.types))

/-- A public name has its authored input, including the chosen result
    alternatives. The selected worker corresponds to this very definition. -/
theorem Entry.definition (e : Entry s root) :
    ∃ t : Values.Translation (e.source.concrete e.translation.selected.named)
      e.translation.selected.selection.context e.graph e.proc,
      e.meaning.findProc? root = some t.checked.proc := by
  let v := e.translation.selected
  obtain ⟨q,found,t,heq⟩ := v.whole.value v.whole.forward.rootMem v.selection.instance_ e.retained
  cases Option.some.inj (found.symm.trans e.found)
  exact ⟨t,heq⟩

def ResultIs (ok : Bool) (out : Slots) (final : Memory) (host : σ) : Specification.Postcondition σ :=
  fun result m last => m = final ∧ last = host ∧ ∃ slots, result = some (ok,slots) ∧ Library.Prefix out slots

/-- Public guarantee shared by both execution paths: the expanded
    source has the stated total postcondition, and the compiled runner
    reaches that result on every sufficient instruction budget. -/
def ResultAt (e : Entry s root) (policy : RunPolicy) (cost : Nat) (args : Slots) (m : Memory)
    (ok : Bool) (out : Slots) (final : Memory) : Prop :=
  (∀ (σ : Type) (oracle : Provider.Oracle σ) (host : σ),
    Specification.Correct e.meaning root policy oracle args m host (ResultIs ok out final host)) ∧
  ∃ slots, Library.Prefix out slots ∧ ∀ fuel, cost ≤ fuel →
    Scheduler.callable e.graph e.proc args policy fuel m = .ok (.returned ok slots,final)

theorem Entry.resultAt (e : Entry s root)
    (ran : Library.Returns e.graph policy n (Machine.frame e.proc args) m ok out final) :
    ResultAt e policy n args m ok out final := by
  obtain ⟨slots,exec,pref⟩ := ran
  constructor
  · intro σ oracle host
    exact Specification.correct_of_exec e.translation.selected.whole e.found exec ⟨rfl,rfl,slots,rfl,pref⟩
  · refine ⟨slots,pref,fun fuel bound => ?_⟩
    simp [Scheduler.callable,show e.graph.procs.any Capabilities.usesSchedule = false from e.serial,Library.more exec bound]
/-- A source operation with the expected argument types, scalar result
    and a proof about the particular worker selected by its compiler. -/
structure Scalar (s : Supplied.Snapshot o) (root : String) (args : List Kind) (result : Kind)
    (proof : Checked → CheckedProc → Type) where
  entry : Entry s root
  parameters : entry.arguments = args
  output : entry.result = result
  worker : proof entry.graph entry.proc

def scalarFrom (t : Supplied.Translation s root) (args : List Kind) (result : Kind)
    {proof : Checked → CheckedProc → Type} (certify : (p : Checked) → (q : CheckedProc) → Option (proof p q)) :
    Result (Scalar s root args result proof) := do
  let e ← Entry.ofSelection t
  if types : e.arguments = args ∧ e.result = result then
    let some w := certify e.graph e.proc | throw s!"'{root}' does not implement the requested operation"
    return ⟨e,types.1,types.2,w⟩
  else throw s!"'{root}' has a different declaration from the requested operation"

def scalar (s : Supplied.Snapshot o) (root : String) (args : List Kind) (result : Kind)
    {proof : Checked → CheckedProc → Type} (certify : (p : Checked) → (q : CheckedProc) → Option (proof p q)) :
    Result (Scalar s root args result proof) := do
  scalarFrom (← Supplied.certify s root) args result certify

end ViveProofs.Libraries
