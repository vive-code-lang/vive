-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Managed.Policy
import Vive.C.Objects.Managed.Decode

namespace Vive.Core.Native.ObjectC.Managed
open C.Objects.Managed (Tree Output Permit)
open C.Objects.Managed.Worker (Start Final Receipt)
open C.Service.Body (Definitions)
open Reference (Memory)

namespace Worker
abbrev program := C.Objects.Managed.Worker.program
abbrev run := C.Objects.Managed.Worker.run
abbrev start := C.Objects.Managed.Worker.start
end Worker

/-- The decision tree is computed twice, from the selected graph
    and from the independently parsed C workers. Internal labels
    disappear. A real nonempty request carries its allocation kind,
    requested elements, live credits and ordinal. -/
structure Agreement (p : Checked) (q : CheckedProc) (defs : Definitions) (symbol : String)
    (xs : List UInt64) (m : Memory) (fuel : Nat) where
  initial : Start
  entered : Worker.start defs symbol xs = some initial
  results : Tree Output
  source : Source.program p q xs m fuel = results
  native : Worker.program defs initial fuel = results
  complete : results.complete
  possible : Realizable results

def check (p : Checked) (q : CheckedProc) (defs : Definitions) (sym : String) (xs : List UInt64) (m : Memory) (fuel : Nat) :
    Result (Agreement p q defs sym xs m fuel) :=
  match declared : Worker.start defs sym xs with
  | none => .error "C parameter initialization failed"
  | some initial =>
    let source := Source.program p q xs m fuel
    if valid : source.complete ∧ Realizable source then
      let native := Worker.program defs initial fuel
      if same : native = source then .ok ⟨initial,declared,source,rfl,same,valid.1,valid.2⟩
      else .error "different managed C allocation decisions or terminal value"
    else .error "unresolved source decision path"

variable {xs : List UInt64} {a : Agreement p q defs sym xs m fuel}

def ResultPair (a : Agreement p q defs sym xs m fuel) (policy : RunPolicy) (permit : Permit) (o : Output) :=
  (∃ slots final, Reference.Machine.exec p policy fuel (Reference.Machine.frame q (Source.args xs)) [] m =
    .ok (.returned o.value.isSome slots,final) ∧ slots[xs.length]? = some (o.value.map Source.value) ∧
      final.attempts = o.attempts ∧ final.held = o.held) ∧
  (∃ state, Worker.run defs a.initial permit fuel = some state ∧ ∃ r : Receipt a.initial state fuel, r.output = o) ∧
  requests (Source.original p q xs m fuel) (Source.permit policy) =
    requests (C.Objects.Managed.Worker.tree defs a.initial fuel) permit

theorem paired (source : a.results.pick (Source.permit policy) = some out) (native : a.results.pick permit = some out)
    (same : requests a.results (Source.permit policy) = requests a.results permit) : ResultPair a policy permit out := by
  rw [←a.source] at source
  rw [←a.native] at native
  refine ⟨Source.execution source,C.Objects.Managed.Worker.reported native,?_⟩
  calc
    _ = requests (Source.program p q xs m fuel) (Source.permit policy) := by simp [Source.program,requests,Tree.trace_observe]
    _ = requests a.results permit := by rw [a.source]; exact same
    _ = requests (Worker.program defs a.initial fuel) permit := by rw [a.native]
    _ = _ := by simp [Worker.program,C.Objects.Managed.Worker.program,requests,Tree.trace_observe]

/-- Every credit bound and attempt denial policy induces both a
    source and a native return with the same requested allocations,
    decisions, status, typed payload, attempts and retained credits. -/
theorem original (a : Agreement p q defs sym xs m fuel) (policy : RunPolicy) :
    ∃ out, ResultPair a policy (Source.permit policy) out := by
  obtain ⟨out,hit⟩ := a.results.reached a.complete (Source.permit policy)
  exact ⟨out,paired hit hit rfl⟩

/-- Conversely, every raw provider decision sequence admitted by
    the C model corresponds to a policy of the original machine. -/
theorem arbitrary (a : Agreement p q defs sym xs m fuel) (permit : Permit) :
    ∃ policy out, ResultPair a policy permit out := by
  obtain ⟨out,hit⟩ := a.results.reached a.complete permit
  have ⟨ok,same⟩ := reproduced a.possible hit
  exact ⟨_,out,paired ok hit same⟩

end Vive.Core.Native.ObjectC.Managed
