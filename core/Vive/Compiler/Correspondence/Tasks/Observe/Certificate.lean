-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Observe.Receive

namespace Vive.Compiler.Correspondence.Tasks.Observe
open Core Reference

open Prefix (Plan)

def outputs (plan : Plan) := List.range' plan.inputs (plan.args.length-plan.inputs)

/-- Tie the complete generated reply protocol and the parent’s
    error decoder to the independently read lexical scope. -/
structure Certificate (launch : Prefix.Certificate source p entry) where
  error : ErrorABI source
  contents : Reply.Buffer
  replies : Reply.Answers launch contents
  observe : Observer launch.body.proc launch.caller.path.exit contents launch.plan.root (outputs launch.plan) error.words

def certify [DecidableEq Instr] (launch : Prefix.Certificate source p entry) : Result (Certificate launch) := do
  let error ← errorABI source
  let ⟨contents,replies⟩ ← Reply.answers launch
  let observe ← observer launch.body.proc launch.caller.path.exit contents launch.plan.root (outputs launch.plan) error.words
  return ⟨error,contents,replies,observe⟩

end Vive.Compiler.Correspondence.Tasks.Observe
