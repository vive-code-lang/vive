-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Linked
import Vive.Core.Reference.Interleaving.Unwind
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Check
import Vive.Core.Typing
import Vive.Compiler.ProofReport.Claims

namespace Vive.Compiler.ProofReport
open Core JsonOutput

abbrev TypeProof (graph : Checked) (root : String) :=
  Certification.Result { notes // Typing.WellTyped graph root notes }

abbrev FrameProof (graph : Checked) (root : String) (hosted := false) :=
  Certification.Result
    (Reference.FrameOccupancy.Composition.Certificate graph.declarations graph root hosted)

open Reference.Interleaving in
inductive Workers (graph : Checked) (root : String)
  | ordinary (cert : Hosted.Certificate graph.declarations graph root)
  | unwind (cert : Hosted.Unwind graph.declarations graph root)

abbrev TreeProof (graph : Checked) (root : String) :=
  Certification.Result (Workers graph root)

open Reference.Interleaving in
def workers (frame : Reference.FrameOccupancy.Composition.Certificate
    graph.declarations graph root true) : TreeProof graph root :=
  if graph.procs.any (fun q => q.code.any (· matches .fault)) then
    Workers.unwind <$> Hosted.unwind frame
  else Workers.ordinary <$> Hosted.check frame

structure ArenaProof (graph : Checked) (root : String) where
  arena : Reference.Ownership.Arena.Certificate graph.declarations graph root
  control : Reference.Interleaving.Hosted.Control graph arena.names
  linear : Result (Reference.Ownership.Arena.Linear.Certificate arena)
  «scoped» : Result (Reference.Ownership.Arena.Scoped.Certificate arena)

def usesArena (graph : Checked) :=
  graph.procs.any fun q => q.code.any (· matches .step (.destination _) ..)

def checkArena (graph : Checked) (root : String) : Result (ArenaProof graph root) := do
  let c ← Reference.Ownership.Arena.certify graph.declarations graph root
  if h : Reference.Interleaving.Hosted.Control graph c.names then
    return ⟨c,h,Reference.Ownership.Arena.Linear.certify c,Reference.Ownership.Arena.Scoped.certify c⟩
  throw "unresolved destination worker or unsupported scheduler exit"

def ArenaProof.report (a : ArenaProof graph root) : Report := fun proofs facts given =>
  let providers := graph.procs.any (·.decl.nativeLeaf.isSome)
  let inputs := given ++ ["Typed inputs and sufficient capacity for live and pending payloads"] ++
    if providers then ["Providers return typed values, confine writes, preserve the destination store and account for resources, including while waiting"] else []
  match a.linear, a.scoped with
  | .ok _, _ => (if providers then conditional else proved)
      ("Vive.Core.Reference.Ownership.Arena.Linear.Certificate.authorized" :: proofs)
      facts ("No open arena on entry" :: inputs)
  | _, .ok _ => (if providers then conditional else proved)
      ("Vive.Core.Reference.Ownership.Arena.Scoped.Certificate.authorized" :: proofs)
      facts (inputs ++ ["Initially open arena IDs precede nextArena and stored payloads match their declared layout",
        "At entry each view names an open arena of its element type. Each ticket uniquely holds a reserved cell of its named view. Transferring an owner includes all its outstanding reservations"])
  | _, .error why =>
    let body := conditional proofs facts (inputs ++
      ["Initially open arena IDs precede nextArena and stored payloads match their declared layout",
       "Each view names an open arena of its element type. Tickets identify reserved cells. Finish has no outstanding ticket"])
    withField body "requiresTicketEvidence" (encode why)

/-- The source and execution reports consume the same checked witnesses. -/
structure EntryChecks (graph : Checked) (root : String) where
  types : TypeProof graph root := Typing.certify graph root
  frame : FrameProof graph root := Reference.FrameOccupancy.Composition.certify graph.declarations graph root
  hosted : Option (FrameProof graph root true) :=
    if frame.isOk || !graph.procs.any (·.decl.nativeLeaf.isSome) then none
    else some (Reference.FrameOccupancy.Composition.certifySupplied graph.declarations graph root)

  arena : Option (Result (ArenaProof graph root)) :=
    if usesArena graph then some (checkArena graph root) else none
  tree : Option (TreeProof graph root) :=
    if let some given := hosted then some (given >>= workers)
    else if frame.isOk || graph.procs.any Parallel.hasGate then
      some (frame >>= (workers ∘ Reference.Interleaving.Hosted.allowProviders))
    else none

end Vive.Compiler.ProofReport
