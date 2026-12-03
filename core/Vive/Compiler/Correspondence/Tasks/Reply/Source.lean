-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Reply.Outcome
import Vive.Compiler.Correspondence.Tasks.Prefix

namespace Vive.Compiler.Correspondence.Tasks.Reply
open Core Reference

def signature (d : Prefix.Demand) : Signature := ⟨d.captures.length,d.outputs⟩

abbrev Answers (launch : Prefix.Certificate source p entry) (buf : Buffer) :=
  Chain launch.caller.tree (launch.plan.children.map signature) (launch.plan.foreground.map signature) buf

def answers (cert : Prefix.Certificate source p entry) : Result ((buf : Buffer) × Answers cert buf) :=
  validate cert.caller.tree _ _

end Vive.Compiler.Correspondence.Tasks.Reply
