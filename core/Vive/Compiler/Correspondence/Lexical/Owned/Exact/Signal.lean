-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Packet
import Vive.Compiler.Correspondence.Marked.Protocol

/-!
# The next lexical observation

Given the replies received so far, the source protocol determines a
single next request or return. Each test reads the initial parameters
and earlier public replies. A caller adds one reply at a time.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

def received (env : Tape) (r : Exchange) := {env with calls := env.calls ++ [r]}

def signal (sigs : Contracts) (sig : Signature) (env : Tape) : Protocol → List Exchange → Option Observation
  | .returns b bs, [] => some (.returned b ((outputs sig b bs).values env))
  | .call target bs _, [] => some (.request target ((inputs sigs target bs).values env))
  | .call _ _ next, r :: tail => signal sigs sig (received env r) (next r.ok) tail
  | .test t next, rest => (t.value env).bind fun b => signal sigs sig env (next b) rest
  | _,_ => none

def ask (sigs : Contracts) (sig : Signature) (args : Slots) (plan : Protocol) (history : List Exchange) :=
  signal sigs sig ⟨args,[]⟩ plan history

private def available (width : Nat) (prior : List Projection) (t : Test) :=
  visible width prior t.lhs && visible width prior t.rhs

private theorem tested {read : Responses} {prior future : List Exchange} {t : Test}
    (ok : available width (ranges read prior) t) :
    t.value (initial width read s prior) = t.value ⟨s,prior ++ future⟩ := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  simp only [Test.value,Atom.word?,same (future := future) a,same (future := future) b]

/-- Expand each handoff to the occupied public positions of its
declared mask. A read of a private position fails validation. -/
def completeRoles (sigs : Contracts) (sig : Signature) (previous : List Projection) : Protocol → Protocol
  | .returns ok bs =>
    let values := outputs sig ok bs
    if values.visible sig.width previous then .returns ok values.bindings else .unsupported "private output operand"
  | .call target bs next =>
    let values := inputs sigs target bs
    if values.visible sig.width previous then
      .call target values.bindings fun ok => completeRoles sigs sig (previous ++ [responses sigs target]) (next ok)
    else .unsupported "private call operand"
  | .test t next =>
    if available sig.width previous t then .test t fun ok => completeRoles sigs sig previous (next ok)
    else .unsupported "private condition operand"
  | .unsupported why => .unsupported why
  | _ => .unsupported "requires a direct lexical protocol"

def Acceptable (sigs : Contracts) (sig : Signature) : Observation → Prop
  | .returned bit out => (sig.exit bit).accepts out
  | .request n args => (request sigs n).accepts args

def observe (sigs : Contracts) (sig : Signature) : Observation → Observation
  | .returned bit out => .returned bit (sig.projection.project out)
  | .request n args => .request n ((request sigs n).projection.project args)

private theorem identify {sigs : Contracts} {sig : Signature} {plan : Protocol}
    (ok : Allows ⟨whole,earlier ++ calls⟩ point (completeRoles sigs sig (ranges (responses sigs) earlier) plan) calls)
    (fits : Acceptable sigs sig point) :
    signal sigs sig (initial sig.width (responses sigs) whole earlier) plan (calls.map (project (responses sigs))) =
      some (observe sigs sig point) := by
  induction plan generalizing earlier calls point with
  | unsupported | free | again | enter => cases ok
  | returns b bs =>
    simp only [completeRoles] at ok
    split at ok <;> try contradiction
    rename_i enough
    cases ok with
    | returns result =>
      simp only [List.map_nil,signal]
      rw [Packet.agrees _ enough result fits]
      rfl
  | test t next ih =>
    simp only [completeRoles] at ok
    split at ok <;> try contradiction
    rename_i can
    cases ok with
    | test pred more =>
      rw [signal,tested can,pred]
      exact ih _ more fits
  | call name bs next ih =>
    simp only [completeRoles] at ok
    split at ok <;> try contradiction
    rename_i enough
    cases ok with
    | request bound =>
      simp only [List.map_nil,signal]
      rw [Packet.agrees _ enough bound fits]
      rfl
    | @call _ _ _ _ _ _ reply target _ more =>
      have sub := ih reply.ok (earlier := earlier ++ [reply]) (by simpa [ranges,target] using more) fits
      simpa [signal,received,initial,project] using sub

theorem ask_selected {sigs : Contracts} {sig : Signature}
    (ok : Allows ⟨frame,calls⟩ point (completeRoles sigs sig [] plan) calls) (fits : Acceptable sigs sig point)
    (entered : (entire sig.width).project frame = args) :
    ask sigs sig args plan (calls.map (project (responses sigs))) = some (observe sigs sig point) := by
  have answer := identify (earlier := []) ok fits
  simpa [ask,initial,entered] using answer

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
