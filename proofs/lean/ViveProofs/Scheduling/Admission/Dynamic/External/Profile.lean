-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Inspect
import ViveProofs.Scheduling.Admission.Dynamic.External.Session
import ViveProofs.Scheduling.Admission.Dynamic.External.Order
import ViveProofs.Concurrency.Interference

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open ViveProofs.Concurrency
open Vive.Compiler.Correspondence
open Interleaving
open Lexical (Verifier HostFrame)
open Vive.Compiler.Inspect (declarations)

private def localPair (p : Checked) (key : String) := (p.findProc? key).any (·.decl.nativeLeaf.isNone)
def localWorkers (p : Checked) := Interference.eachGate p fun fork => localPair p fork.left.name && localPair p fork.right.name

private theorem localFound (h : localPair p key) : Engine.Resolved p key := by
  cases found : p.findProc? key <;> simp only [localPair,found,Option.any] at h
  · contradiction
  exact ⟨_,by rw [Machine.findProc,found],h⟩

theorem resolves (h : localWorkers p) : Engine.WorkersReady p := by
  intro q pc s mem site
  obtain ⟨lo,ro⟩ := Bool.and_eq_true_iff.mp (Interference.eachGate.member h mem site)
  exact ⟨localFound lo,localFound ro⟩

structure Workers (src : Lexical.Borrowed.Program) (p : Checked) (name target : String) (nominal := false)
    extends Sequential src p name target nominal true where
  scope : Hosted.Certificate (declarations p) p target
  runnable : Runnable.Certificate (declarations p) p scope.proc scope.frame.names
  validOps : Interference.inventory p Interference.allowed
  replayable : Serial.replayable p
  resolvedArms : Engine.WorkersReady p

theorem Workers.local_ (c : Workers src p name target nominal) : Engine.Children p := Engine.WorkersReady.children c.resolvedArms

def workers (seq : Sequential src p name target nominal true) : Result (Workers src p name target nominal) := do
  let raw := declarations p
  let scope ← (Hosted.certify raw p target).mapError reprStr
  let cuts ← (Authority.certify p).mapError reprStr
  let run ← (Runnable.certify raw p target scope.proc scope.frame.names scope.resolved cuts).mapError reprStr
  if valid : Interference.inventory p Interference.allowed ∧ Serial.replayable p ∧ localWorkers p then
    return ⟨seq,scope,run,valid.1,valid.2.1,resolves valid.2.2⟩
  throw "worker projection requires ordinary instructions and local fork targets"

def certify {src : Lexical.Borrowed.Program} (reader : Verifier src) (p : Checked) (symbol : String → String)
    (name target : String) (nominal := false) : Result (Workers src p name target nominal) := do
  workers (← prepare reader p symbol name target nominal true)

/-- Two complementary descriptions of the same provider.
    The worker contract applies to typed calls in the graph;
    the lexical contract identifies the words on each exit. -/
structure Supplies (p : Checked) (names : List String) (d : Hosted.Driver σ) (poll : Poller σ) : Prop where
  linked : Linked p d poll
  replies : Hosted.Respondent p names d
  words : HostFrame.conforms p (immediate poll)

end ViveProofs.Scheduling.Admission.Dynamic.External
