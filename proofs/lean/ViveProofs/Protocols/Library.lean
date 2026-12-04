-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Protocols.Reference.Source
import Vive.Core.Reference.Library.Protocols
import Vive.Compiler.Inspect

/-! Capture a concrete protocol instance after source checking and
    monomorphization. The selected body can be an entry or a library
    method reached from that entry. -/
namespace ViveProofs.Protocols.Library

open Vive.Core

abbrev Contract := Checked → CheckedProc → Type

structure Body (files : Vive.Source.Files) (root name : String)
    (kind : Contract := Vive.Core.Reference.Library.Protocols.Instance) where
  program : Checked
  compiled : ViveProofs.Protocols.Reference.graph files root = .ok program
  proc : CheckedProc
  found : program.findProc? name = some proc
  protocol : kind program proc

private def capture {kind : Contract} (assess : ∀ p q, Option (Result (kind p q)))
    (files : Vive.Source.Files) (root name : String) : Result (Body files root name kind) :=
  match loaded : ViveProofs.Protocols.Reference.graph files root with
  | .error reason => .error reason
  | .ok p => match found : p.findProc? name with
    | none => .error s!"'{name}' is outside the selected graph"
    | some q => do
      let some result := assess p q
        | throw s!"no library protocol for '{q.decl.sourceName}'"
      return ⟨p,loaded,q,found,← result⟩

def select := capture Vive.Core.Reference.Library.Protocols.assess

def taskClaim := capture (kind := Vive.Core.Reference.Library.TaskGroup.Claim.Certificate) fun p q =>
  (Vive.Core.Reference.Library.TaskGroup.Claim.certify? p q).map .ok

def taskLane := capture (kind := Vive.Core.Reference.Library.TaskGroup.Lane.Certificate) fun p q =>
  (Vive.Core.Reference.Library.TaskGroup.Lane.certify? p q).map .ok

abbrev LinkedLane (p : Checked) (q : CheckedProc) :=
  Vive.Core.Reference.Library.TaskGroup.Lane.Linked (Vive.Compiler.Inspect.declarations p) p q

def linkedLane := capture (kind := LinkedLane) fun p q =>
  (Vive.Core.Reference.Library.TaskGroup.Lane.link? (Vive.Compiler.Inspect.declarations p) p q).map .ok

abbrev LinkedWorkers (p : Checked) (q : CheckedProc) :=
  Vive.Core.Reference.Library.TaskGroup.Workers.Linked (Vive.Compiler.Inspect.declarations p) p q

def taskWorkers := capture (kind := LinkedWorkers) fun p q =>
  (Vive.Core.Reference.Library.TaskGroup.Workers.link? (Vive.Compiler.Inspect.declarations p) p q).map .ok

def taskPair := capture (kind := Vive.Core.Reference.Library.TaskPair.Pair) fun p q =>
  (Vive.Core.Reference.Library.TaskPair.pair? p q).map .ok

def pairClient := capture (kind := Vive.Core.Reference.Library.TaskPair.Client.Plan) fun p q =>
  (Vive.Core.Reference.Library.TaskPair.Client.select? p q).map .ok

def cooperativePair := capture (kind := Vive.Core.Reference.Library.TaskPair.Cooperative.Certificate) fun p q =>
  (Vive.Core.Reference.Library.TaskPair.Cooperative.certify? p q).map .ok

def taskRecovery := capture (kind := Vive.Core.Reference.Library.TaskGroup.Recovery.Linked) fun p q =>
  (Vive.Core.Reference.Library.TaskGroup.Recovery.link? p q).map .ok

abbrev LinkedGroup (p : Checked) (q : CheckedProc) :=
  Vive.Core.Reference.Library.TaskGroup.Group.Linked (Vive.Compiler.Inspect.declarations p) p q

def taskGroup := capture (kind := LinkedGroup) fun p q =>
  (Vive.Core.Reference.Library.TaskGroup.Group.link? (Vive.Compiler.Inspect.declarations p) p q).map .ok

abbrev ScheduledGroup (p : Checked) (q : CheckedProc) :=
  Vive.Core.Reference.Library.TaskGroup.Scheduled.Public.Certificate (Vive.Compiler.Inspect.declarations p) p q

def scheduledGroup := capture (kind := ScheduledGroup) fun p q =>
  (Vive.Core.Reference.Library.TaskGroup.Scheduled.Public.certify? (Vive.Compiler.Inspect.declarations p) p q).map .ok

abbrev RepeatedGroup (p : Checked) (q : CheckedProc) :=
  Vive.Core.Reference.Library.TaskGroup.Repeated.Linked (Vive.Compiler.Inspect.declarations p) p q

def repeatedGroup := capture (kind := RepeatedGroup) fun p q =>
  (Vive.Core.Reference.Library.TaskGroup.Repeated.certify? (Vive.Compiler.Inspect.declarations p) p q).map .ok

abbrev PreservingGroup (p : Checked) (q : CheckedProc) :=
  Vive.Core.Reference.Library.TaskGroup.Preserving.Linked (Vive.Compiler.Inspect.declarations p) p q

def preservingGroup := capture (kind := PreservingGroup) fun p q =>
  (Vive.Core.Reference.Library.TaskGroup.Preserving.certify? (Vive.Compiler.Inspect.declarations p) p q).map .ok

abbrev Borrowed (k : Vive.Core.Reference.Library.BorrowedCallback.Kind) (p : Checked) (q : CheckedProc) :=
  Vive.Core.Reference.Library.BorrowedCallback.Plan k (Vive.Compiler.Inspect.declarations p) p q

def borrowed (k : Vive.Core.Reference.Library.BorrowedCallback.Kind) := capture (kind := Borrowed k) fun p q =>
  (Vive.Core.Reference.Library.BorrowedCallback.select? k (Vive.Compiler.Inspect.declarations p) p q).map .ok

abbrev LineCancel (p : Checked) (q : CheckedProc) :=
  Vive.Core.Reference.Library.VisitLines.Cancel.Plan (Vive.Compiler.Inspect.declarations p) p q

def lineCancel := capture (kind := LineCancel) fun p q =>
  (Vive.Core.Reference.Library.VisitLines.Cancel.select? (Vive.Compiler.Inspect.declarations p) p q).map .ok

abbrev LineScore (p : Checked) (q : CheckedProc) :=
  Vive.Core.Reference.Library.VisitLines.Score.Plan (Vive.Compiler.Inspect.declarations p) p q

def lineScore := capture (kind := LineScore) fun p q =>
  (Vive.Core.Reference.Library.VisitLines.Score.select? (Vive.Compiler.Inspect.declarations p) p q).map .ok

abbrev Aggregate (p : Checked) (q : CheckedProc) :=
  Vive.Core.Reference.Library.TaskGroup.Aggregate.Plan (Vive.Compiler.Inspect.declarations p) p q

def aggregate := capture (kind := Aggregate) fun p q =>
  (Vive.Core.Reference.Library.TaskGroup.Aggregate.select? (Vive.Compiler.Inspect.declarations p) p q).map .ok

abbrev Checksum (p : Checked) (q : CheckedProc) :=
  Vive.Core.Reference.Library.TaskGroup.Checksum.Plan (Vive.Compiler.Inspect.declarations p) p q

def checksum := capture (kind := Checksum) fun p q =>
  (Vive.Core.Reference.Library.TaskGroup.Checksum.select? (Vive.Compiler.Inspect.declarations p) p q).map .ok

def sharedNew := capture Vive.Core.Reference.Library.SharedCell.Creation.assess

def sharedCell := capture Vive.Core.Reference.Library.SharedCell.assess

abbrev VerifiedEdit (p : Checked) (q : CheckedProc) :=
  Vive.Core.Reference.Library.SharedCell.Edit.Certificate (Vive.Compiler.Inspect.declarations p) p q

def sharedEdit := capture (kind := VerifiedEdit) fun p q =>
  (Vive.Core.Reference.Library.SharedCell.Edit.certify? (Vive.Compiler.Inspect.declarations p) p q).map .ok

theorem Body.behavior (b : Body files root name) :
    Vive.Core.Reference.Library.Dialogue.Implements b.program b.proc b.protocol.inputs b.protocol.script :=
  b.protocol.behavior

end ViveProofs.Protocols.Library
