-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Reply.Relay

namespace Vive.Compiler.Correspondence.Tasks.Reply
open Core Reference

open Partition (Gate position sent helperCall)
open Scheduler (Activation)
open Interleaving.Schedule (run run_append)
open Interleaving (noGrants)
open Calls (stage)

def Layout.ports (s : Layout) (n : Nat) := List.range' (n-s.width) s.width

/-- The status and payload pass through the outer window call in
    the trailing result cells of the partition helper. -/
structure Projection (gate : Gate p q dir n) (layout : Layout) where
  arity : gate.dispatch.proc.decl.args.length = n+2
  replies : Monitor gate.dispatch.proc 0 gate.site layout (layout.ports (n+2))
  relay : Relays n (layout.ports (n+2))

def projection (gate : Gate p q dir n) (layout : Layout) : Result (Projection gate layout) := do
  let ports := layout.ports (n+2)
  let reply ← monitor gate.found gate.fallible layout ports
  if ok : gate.dispatch.proc.decl.args.length = n+2 ∧ Relays n ports then
    return ⟨ok.1,reply,ok.2⟩
  throw "the window call drops a return value or the original byte root"

/-- On denial the caller is still active. For a join its operands
    have moved into the workers. Both share the saved window call. -/
def Edge.caller (a : Activation) (site : Parallel.Site) (e : Edge) : Activation :=
  position a a.frame.pc <| match e with
    | .denied => a.frame.slots
    | .joined .. => moveArgs a.frame.slots (site.left.slots ++ site.right.slots)

def Edge.ready (a : Activation) (site : Parallel.Site) (values : Frames) (lb rb : Array System.Row) (edge : Edge) :=
  edge.task (edge.caller a site) site values lb rb

theorem Edge.size : ((e : Edge).caller a site).frame.slots.size = a.frame.slots.size := by
  cases e <;> simp [caller,position,moveArgs_size]

variable {a : Activation} {edge : Edge} {rest : Slots} {gate : Gate p a.frame.proc dir rest.size} {layout : Layout}

def standing (g : Gate p q dir rest.size) (a : Activation) (base : ByteView) (pivot : Nat) (banks : Array System.Row) :=
  (helperCall a base pivot rest).enter g.dispatch.proc (sent dir base pivot rest) banks

/-- From a ready join or denied launch, the scheduler delivers the
    result to the enclosing window helper. The reply protocol and
    the original editable descriptor both survive restoration. -/
theorem Projection.resumes (x : Projection gate layout) (held : a.held = noGrants)
    (possible : edge.possible policy) (time : ticks.length = (x.replies.footer edge).val) :
    let dispatch := standing gate a base pivot banks
    ∃ bs out, run p cfg policy (edge.ready dispatch gate.site values lb rb) w ((first :: ticks) ++ [last]) =
        .ok (.active (stage a bs 4 out),w) ∧
      Reports values (layout.ports (rest.size+2)) (layout.expected edge) out ∧
      out[0]? = some (Partition.view base) := by
  let c := helperCall a base pivot rest
  let d := standing gate a base pivot banks
  let parked := edge.caller d gate.site
  have size : parked.frame.slots.size = width parked.frame.proc := by
    rw [show parked.frame.slots.size = d.frame.slots.size from Edge.size]
    change (entrySlots gate.dispatch.proc (sent dir base pivot rest)).size = width gate.dispatch.proc
    simp [entrySlots,sent,width,x.arity]; omega
  let m : Monitor parked.frame.proc parked.frame.pc gate.site layout (layout.ports (rest.size+2)) := x.replies
  obtain ⟨returned,pc,out,ran,done,len,reads⟩ := m.reaches (p := p) (cfg := cfg) (values := values)
    (lb := lb) (rb := rb) (tick := first) (w := w) rfl possible size time
  have two : 2 ≤ out.size := by
    change out.size = width gate.dispatch.proc at len
    unfold width at len
    rw [x.arity] at len
    omega
  obtain ⟨bs,relay⟩ := c.returned (q := gate.dispatch.proc) (inputs := sent dir base pivot rest)
    (banks := banks) (last := returned) (slots := out) (p := p) (cfg := cfg) (policy := policy)
    (w := w) (tick := last) held done
  change run p cfg policy (edge.ready d gate.site values lb rb) w (first :: ticks) = .ok (.active (stage d returned pc out),w) at ran
  change Scheduler.step p cfg policy last w (.active (stage d returned pc out)) =
    .ok (.active (stage a bs 4 (c.restore out)),w) at relay
  refine ⟨bs,c.restore out,?_,x.relay.restore reads two⟩
  rw [run_append,ran]
  simp only [bind,Except.bind,run,relay]

/-- With no enclosing call, the next visit returns the complete
    result to the parent join. This is independent of tick choices
    through the whole projection of the ready result. -/
theorem Projection.returns (x : Projection gate layout) (held : a.held = noGrants) (empty : a.stack = [])
    (possible : edge.possible policy) (time : ticks.length = (x.replies.footer edge).val) :
    let dispatch := standing gate a base pivot banks
    ∃ bs out, run p cfg policy (edge.ready dispatch gate.site values lb rb) w (((first :: ticks) ++ [last]) ++ [finish]) =
        .ok (.returned (.returned true out) noGrants bs,w) ∧
      Reports values (layout.ports (rest.size+2)) (layout.expected edge) out ∧
      out[0]? = some (Partition.view base) := by
  obtain ⟨bs,out,ran,fields⟩ := x.resumes (base := base) (pivot := pivot) (banks := banks) (first := first) (last := last)
    (cfg := cfg) (w := w) (values := values) (lb := lb) (rb := rb) held possible time
  have final_ := returned (a := {a with banks := bs}) (p := p) (cfg := cfg) (policy := policy)
    (tick := finish) (w := w) (s := out) empty (gate.helper.site 4)
  change Scheduler.step p cfg policy finish w (.active (stage a bs 4 out)) = .ok (.returned (.returned true out) a.held bs,w) at final_
  rw [held] at final_
  refine ⟨bs,out,?_,fields⟩
  rw [run_append,ran]
  simp only [bind,Except.bind,run,final_]

end Vive.Compiler.Correspondence.Tasks.Reply
