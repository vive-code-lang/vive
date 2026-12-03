-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Divergence.Backward
import ViveProofs.Ownership.Divergence.Forward
import Vive.Compiler.Correspondence.Operation.Execution

/-!
# Infinite executions of lexical owners and private operations

`family_iff` applies to any checked source program and retained
entry. `lexical_iff` and `operation_iff` use the same input and
native response contracts as the finite invocation theorems.
`Paths.Diverges` admits an infinite sequence of replies and descents
through retained calls. A finite prefix may lead to an infinite
silent lexical search or a diverging opaque worker. Certified
prefixes reach their next public action in finite time. An opaque
local worker supplies its own serial divergence at the requested
arguments, memory and host state. A native response is an atomic
transition. At a native call, further execution requires a reply.

`forward` expands every visible step into a nonempty segment of the
serial Reference machine. `backward` follows its actual transitions
to the next public action. An infinite execution under a suspended
caller either continues within its callee or returns to a caller
with an infinite continuation. Both directions permit multiple
responses at each native request.
-/
namespace ViveProofs.Ownership
open Vive.Core Reference

namespace Divergence
open Vive.Compiler.Correspondence
open Lexical.Owned.Exact
open ViveProofs.Divergence (Configuration Advances Segment Diverges)
variable {g : Checked} {ctx : Session g σ} {prog : Lexical.Owned.Exact.Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}


open FrameOccupancy.Composition (Inputs)

theorem family_iff (family : Family prog g) (session : Session g σ) (own : (prog.definition session.root).isSome) :
    Forever prog session (.start session.root session.args session.mem session.host) ↔
      Diverges g session.policy session.oracle ⟨Machine.frame session.proc session.args,[],session.mem,session.host⟩ :=
  ⟨fun d => forward family (Paths.initial family own) d [], fun d => backward family (Paths.initial family own) d⟩

def Possible (p : Lexical.Owned.Exact.Program) (g : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (root : String) (args : Slots) (m : Memory) (h : σ) :=
  Paths.Diverges p (replies p.contracts (Lexical.Owned.External g policy oracle)) (Busy g policy oracle)
    (.start root args m h)

theorem lexical_iff (cert : Lexical.Owned.Exact.Certificate catalog g named root)
    (inputs : Inputs g.records cert.worker.decl args) (supplied : Provider.Supplies g oracle (Typed.Reply g.records)) :
    Possible cert.source g policy oracle root args m h ↔ Diverges g policy oracle ⟨Machine.frame cert.worker args,[],m,h⟩ :=
  family_iff cert.family (cert.session policy inputs supplied m h) cert.included

theorem operation_iff (cert : Operation.Execution.Certificate catalog ns g q)
    (inputs : Inputs g.records q.decl args) (supplied : Provider.Supplies g oracle (Typed.Reply g.records)) :
    Possible (Operation.Execution.program catalog ns g) g policy oracle q.decl.name args m h ↔
      Diverges g policy oracle ⟨Machine.frame q args,[],m,h⟩ :=
  family_iff cert.family (cert.session policy inputs supplied m h) cert.included

end Divergence

end ViveProofs.Ownership
