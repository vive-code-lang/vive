-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Host.Owned.External
import ViveProofs.Scheduling.Lexical.Host.Owned.Projection
import ViveProofs.Scheduling.Lexical.Host.Certificate

namespace ViveProofs.Scheduling.Lexical.Host.Owned
open Vive.Core Reference

open Vive.Compiler.Correspondence
open ViveProofs.HostEntry (HostProducts Prepared)

def nonfault : Instr → Bool | .fault => false | _ => true
def faultFree (g : Checked) := ∀ q ∈ g.procs, q.code.toList.all nonfault = true
instance : Decidable (faultFree g) := by unfold faultFree; infer_instance
local instance : Decidable (HostProducts rs) := by unfold HostProducts; infer_instance

/-- The request protocol for an owned value declaration uses
    its retained lexical body. Calls outside that language use
    the independently expanded workers of the same source. -/
structure Caller (catalog : Catalog) (input : Checked) (name : String) where
  graph : Checked
  names : Selection.Names
  selection : Selection.Validation (Selection.standalone input) input graph names name
  original : Whole.Certificate catalog selection
  left : covers original.forward
  right : covers original.backward
  body : Lexical.Owned.Exact.Certificate catalog graph names name
  prepared : Prepared input name graph body.worker
  products : HostProducts graph.records
  projection : visible body.worker.decl (body.source.contracts name).projection
  serial : graph.procs.any Capabilities.usesSchedule = false

structure Certificate (catalog : Catalog) (input : Checked) (name : String) extends Caller catalog input name where
  exits : faultFree graph

private def require (condition : Prop) [Decidable condition] (why : String) : Result (PLift condition) :=
  if h : condition then .ok ⟨h⟩ else .error why

def read (host : Host.Target input name) (catalog : Catalog) : Result (Caller catalog input name) := do
  let graph := host.graph
  let names ← host.names
  let c ← Lexical.Owned.Exact.certifyProgram catalog graph names name
  let sel ← Selection.validate (Selection.standalone input) input graph names name
  let src ← Whole.certify catalog sel
  let ⟨family⟩ ← require (covers src.forward ∧ covers src.backward) "a worker lies outside the checked source family"
  let ⟨inputs⟩ ← require (HostProducts graph.records) "unsupported host record"
  let ⟨outputs⟩ ← require (visible c.worker.decl (c.source.contracts name).projection) "a host output has no public lexical role"
  let ⟨serial⟩ ← require (graph.procs.any Capabilities.usesSchedule = false) "owned execution requires a scheduler proof"
  have prepared := host.prepared
  have same : host.proc = c.worker := Option.some.inj (prepared.resolved.symm.trans c.original.selected)
  return ⟨graph,names,sel,src,family.1,family.2,c,same ▸ prepared,inputs,outputs,serial⟩

def Caller.clean (c : Caller cat p name) : Result (Certificate cat p name) := do
  let ⟨exits⟩ ← require (faultFree c.graph) "an owned worker can fault"
  return ⟨c,exits⟩

def check (host : Host.Target input name) (catalog : Catalog) : Result (Certificate catalog input name) :=
  read host catalog >>= Caller.clean

def certify (catalog : Catalog) (input : Checked) (name : String) : Result (Certificate catalog input name) := do
  check (← Host.prepare input name) catalog

end ViveProofs.Scheduling.Lexical.Host.Owned
