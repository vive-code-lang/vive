-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.HostEntry
import ViveProofs.HostEntry.Locations
import ViveProofs.Execution.ByteOrigins
import Vive.Core.Reference.OctetLifetime.Lifetime

namespace ViveProofs.HostEntry
open Vive.Core Reference Vive.Compiler
variable {report : RunReport} {regions : Array ByteArray}
open ByteOrigin (Present Within)
open OctetLifetime (stock store Inventory)

/-- The checks refer to the graph the public runner executes after
    specialization and assembly fallback. -/
structure ByteEntry [ByteOrigin.Measure] (p : Checked) (name : String) where
  graph : Checked
  proc : CheckedProc
  prep : Prepared p name graph proc
  typing : ∃ notes, Typing.WellTyped graph name notes
  workers : ProofReport.Workers graph name
  plan : ByteOrigin.Plan graph

def certifyBytes [ByteOrigin.Measure] (p : Checked) (name : String) : Result (ByteEntry p name) :=
  match h : prepareHostEntry p name with
  | .error msg => .error msg
  | .ok e => do
    let checks : ProofReport.EntryChecks e.program name := {}
    let typed ← checks.types.mapError reprStr
    let some tree := checks.tree | throw "missing frame certificate for byte descriptors"
    let workers ← tree.mapError reprStr
    let plan ← (ByteOrigin.certify e.program).mapError reprStr
    return ⟨_, _, Prepared.checked h, ⟨_, typed.property⟩, workers, plan.down⟩

def certifyPhysical (p : Checked) (name : String) : Result (@ByteEntry ByteOrigin.Measure.bytes p name) :=
  @certifyBytes ByteOrigin.Measure.bytes p name

private theorem ByteEntry.input [ByteOrigin.Measure] (c : ByteEntry p name) (forms : RecordForms p.records)
    (bound : Initial c.graph c.proc.decl xs args m) : FrameOccupancy.Composition.Inputs c.graph.records c.proc.decl args := by
  obtain ⟨_, typed⟩ := c.typing
  exact bound.typed (host_products (c.prep.forms forms)) typed c.prep.resolved

/-- Every selected read on a serial provider path has an occupied
    region and a fitting interval. `Session` retains the corresponding
    source and inventory of the entire caller stack. -/
theorem ByteEntry.serialSpans [ByteOrigin.Measure] (c : ByteEntry p name) (forms : RecordForms p.records)
    (bound : Initial c.graph c.proc.decl xs args m) (replies : ByteOrigin.Replies c.graph oracle)
    (ran : Provider.Prefix c.graph policy oracle c.proc args m before f ks n after) :
    ByteOrigin.Spans c.graph f n ∧ ByteOrigin.Session c.graph (stock m) (ByteOrigin.Summary c.graph c.proc args) (stock m) f ks n := by
  obtain ⟨typed, state⟩ := Execution.bytePrefix c.workers c.plan c.prep.resolved (c.input forms bound)
    bound.measured bound.packed replies ran
  exact ⟨state.spans (other := OctetLifetime.Counts.empty) typed, state⟩

theorem ByteEntry.serial [ByteOrigin.Measure] (c : ByteEntry p name) (forms : RecordForms p.records)
    (bound : Initial c.graph c.proc.decl xs args m) (replies : ByteOrigin.Replies c.graph oracle)
    (ran : Provider.Prefix c.graph policy oracle c.proc args m before f ks n after) :
    ByteOrigin.Reads f n ∧ ByteOrigin.Session c.graph (stock m) (ByteOrigin.Summary c.graph c.proc args) (stock m) f ks n := by
  obtain ⟨spans, state⟩ := c.serialSpans forms bound replies ran
  exact ⟨spans.reads, state⟩

/-- The closed scheduler keeps the same region inventory across
    every choice of workers. `Snapshot.reads` applies at any focus. -/
theorem ByteEntry.schedule [ByteOrigin.Measure] {w : Scheduler.World} (c : ByteEntry p name) (forms : RecordForms p.records)
    (bound : Initial c.graph c.proc.decl xs args w.memory)
    (ran : Interleaving.Schedule.run c.graph cfg policy (Interleaving.Execution.start c.proc args banks) w ticks = .ok (t, v)) :
    ByteOrigin.Snapshot c.graph c.proc args w.memory t v.memory :=
  Execution.byteSchedule c.workers c.plan c.prep.resolved (c.input forms bound) bound.measured bound.packed ran

theorem ByteEntry.callable [ByteOrigin.Measure] (c : ByteEntry p name) (forms : RecordForms p.records)
    (bound : Initial c.graph c.proc.decl xs args m)
    (run : Scheduler.callable c.graph c.proc args policy fuel m = .ok (stop, n)) :
    OctetLifetime.Outcome (ByteOrigin.Summary c.graph c.proc args) (stock m) n stop :=
  Execution.byteCallable c.workers c.plan c.prep.resolved (c.input forms bound) bound.measured bound.packed run

/-- Each externally backed result comes from a literal or a particular
    host input. A result carrying its own bytes requires a declared
    storage source and a window within an issued image. -/
theorem Initial.returned [ByteOrigin.Measure] (init : Initial g q.decl xs args m) (ret : ByteOrigin.Returned g q args out)
    (ix : i < q.decl.args.length) (has : Present out[i]! v) :
    let bytes := ByteOrigin.span g q i v
    if bytes.external then
      ByteOrigin.Literal g bytes ∨ ∃ j base, Supplied q.decl.args xs g.byteData.size j base ∧ Within base bytes
    else ByteOrigin.HeldResult q i bytes := by
  dsimp only
  rcases ret.source ix has with (lit | ⟨j, base, seen, size⟩) | held
  · have ext : (ByteOrigin.span g q i v).external := by
      obtain ⟨_, _, eq, _⟩ := lit
      rw [ByteView.external, eq]; rfl
    rw [if_pos ext]
    exact .inl lit
  · rw [init.unit seen, ByteView.extent_one] at size
    have bound := (init.locations j).mp seen
    have ext : (ByteOrigin.span g q i v).external := by
      obtain ⟨_, _, _, loc⟩ := bound.location
      rw [ByteView.external, size.region, loc]; rfl
    rw [if_pos ext]
    exact .inr ⟨j, base, bound, size⟩
  · rwa [if_neg held.no_external]

/-- A mutable view at either ordinary exit always has external backing. -/
theorem Initial.returned_mutable [ByteOrigin.Measure] (init : Initial g q.decl xs args m)
    (ret : ByteOrigin.Returned g q args out) (ix : i < q.decl.args.length) (has : Present out[i]! v)
    (mutable : q.decl.slots[i]!.ty.isExclusiveView) : v.external := by
  by_cases ext : v.external
  · exact ext
  have absent : ¬(ByteOrigin.span g q i v).external := by
    rw [ByteOrigin.span]
    exact ext
  have held := init.returned ret ix has
  simp only [if_neg absent] at held
  have read := held.storage.1
  generalize q.decl.slots[i]!.ty = ty at mutable read
  unfold Ty.readsOctets at read
  split at read <;> contradiction

/-- At every prefix and on every exit, each original row occupies
    its original index with its original extent. -/
theorem Initial.retained (init : Initial g d xs args m) (inv : Inventory (stock m) n residual)
    (i : Nat) (found : (emitted xs)[i]? = some r) :
    (store n).extent (g.byteData.size + i) = some r.data.size := by
  apply inv.present
  rw [init.memory]
  have row : (table g xs)[g.byteData.size + i]? = some r := by
    rw [table, List.getElem?_append_right (by simp [literals])]
    simpa [literals, Nat.add_sub_cancel_left] using found
  simp [store, OctetLifetime.Store.extent, OctetLifetime.Store.read, HostEntry.memory, row]

/-- The external region table begins with the original regions, in
    host occurrence order. An ordinary success or refusal ends the
    table there. A fault can interrupt a temporary materialization. -/
structure ByteReport (xs : List HostInput) (report : RunReport) (regions : Array ByteArray) : Prop where
  extents : ∀ (i : Nat) r, (emitted xs)[i]? = some r → regions[i]?.map ByteArray.size = some r.data.size
  count : report.fault = none → regions.size = (emitted xs).length

private theorem dropAt (xs : Array α) (i j : Nat) : (xs.drop i)[j]? = xs[i + j]? := by
  simp only [Array.drop, Array.getElem?_extract, Nat.min_self]
  split
  · rfl
  · exact (getElem?_neg xs (i + j) (by omega)).symm

private theorem extents (seen : Reported g d stop n report regions) (init : Initial g d xs args m)
    (inv : Inventory (stock m) n residual) (i : Nat) (found : (emitted xs)[i]? = some r) :
    regions[i]?.map ByteArray.size = some r.data.size := by
  have kept := init.retained inv i found
  simp only [OctetLifetime.Store.extent, OctetLifetime.Store.read, store] at kept
  split at kept
  · contradiction
  rw [seen.external, dropAt]
  exact kept

theorem ByteEntry.observed [ByteOrigin.Measure] (c : ByteEntry p name) (forms : RecordForms p.records)
    (ran : runHostObserved p name xs fuel policy = .ok (report, regions)) : ByteReport xs report regions := by
  obtain ⟨args, m, stop, n, init, run, seen⟩ := c.prep.invokes.mp ran
  have summary := c.callable forms init run
  cases stop with
  | fault msg =>
    obtain ⟨_, inv⟩ := summary
    exact ⟨fun i _ hit => extents seen init inv i hit, by simp [seen.fault_iff.mpr rfl]⟩
  | returned =>
    obtain ⟨_, inv⟩ := summary
    refine ⟨fun i _ hit => extents seen init inv i hit, fun _ => ?_⟩
    have eq := (inv.finished init.packed).count
    simp [seen.external, Array.drop, Array.size_extract, eq, init.memory, HostEntry.memory, table, literals, Nat.add_sub_cancel_left]

theorem ByteReport.widths (result : ByteReport xs report regions) (ordinary : report.fault = none) :
    regions.toList.map ByteArray.size = (emitted xs).map (fun r => r.data.size) := by
  apply List.ext_getElem?
  intro i
  by_cases inside : i < (emitted xs).length
  · simpa [inside] using result.extents i _ (getElem?_pos (emitted xs) i inside)
  · have none_ : ¬ i < regions.size := by rwa [result.count ordinary]
    simp [getElem?_neg regions i none_, getElem?_neg (emitted xs) i inside]

theorem file_bytes [ByteOrigin.Measure] (compiled : Vive.Compiler.fromFiles files = .ok p) (entry : ByteEntry p name)
    (ran : runHostObserved p name xs fuel policy = .ok (report, regions)) : ByteReport xs report regions :=
  entry.observed (Vive.Compiler.file_forms compiled) ran

theorem source_bytes [ByteOrigin.Measure] (compiled : Vive.Compiler.fromSource src = .ok p) (entry : ByteEntry p name)
    (ran : runHostObserved p name xs fuel policy = .ok (report, regions)) : ByteReport xs report regions :=
  entry.observed (Vive.Compiler.source_forms compiled) ran

end ViveProofs.HostEntry
