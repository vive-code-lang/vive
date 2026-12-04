-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Bytes
import ViveProofs.Renderer.Views.Services.Call
import ViveProofs.Renderer.Views.Services.Inputs

/-! # Standard byte comparisons through the public C ABI

    The C caller supplies two read-only views, which can overlap.
    Their unsigned lexicographic order determines the comparison
    word. The equality result observes both lengths and the entire
    common prefix. The worker preserves the input memory. -/
namespace ViveProofs.Renderer.Views.Services.Comparison
open Vive Vive.Core Reference.Library.Bytes.Order
open C.Views.Runtime (Environment Active)
open ABI (Caller)
variable {s : Supplied.Snapshot}

structure Certificate (s : Supplied.Snapshot) (root : String) (req : Compiler.Rendered.Request) (q : Query)
    (profile : Option Bool := none) where
  model : Libraries.Bytes.ReadCertificate s root q
  code : Code req model.entry profile

def certify (s : Supplied.Snapshot) (root : String) (req : Compiler.Rendered.Request) (q : Query)
    (profile : Option Bool := none) : Result (Certificate s root req q profile) := do
  let model ← Libraries.Bytes.certifyRead s root q
  return ⟨model,← Services.inspect req model.entry profile⟩

def pair (h : Caller) (m : Reference.Memory) : Pair := ⟨ABI.viewOf (h.view 0),ABI.viewOf (h.view 1),m⟩

theorem sized (h : Caller) (m : Reference.Memory) : (pair h m).Sized :=
  ⟨(h.view 0).len.toNat_lt,(h.view 1).len.toNat_lt⟩

namespace Certificate
variable (c : Certificate s root req q profile) {h : Caller} {m : Reference.Memory} {env : Environment}

abbrev wrapper := c.code.header.wrapper

theorem layout : c.wrapper.inputs.map C.Views.Mode.kind = [.bytes false,.bytes false] ∧ c.wrapper.outputs.length = 1 := by
  apply form (ABI.signature c.code.header.layout)
  rw [original c.code]
  exact c.model.worker.signature

theorem answers (rt : C.Views.Runtime.Checked env.clang header)
    (active : Active env h.bigEndian header) (macros : C.Scalar.Helpers) (ok : ABI.Supplied c.wrapper h m) :
    Delivered c.code env header macros h m m (some [q.answer (pair h m)]) := by
  let p := pair h m
  have run := c.model.entry.resultAt (c.model.worker.runs p (sized h m) {})
  have frame_ : h.logical c.wrapper.outputs.length = PrefixWorker.args p := by
    unfold ABI.Caller.logical
    rw [inputs ok.args c.layout.1,c.layout.2]
    rfl
  have width : (PrefixWorker.outputs p (q.answer p)).size = c.model.entry.proc.decl.args.length := by
    have len := congrArg List.length c.model.worker.signature
    simpa only [List.length_map] using len.symm
  have returned := resultAt rt active macros c.code run ok frame_ width
  have count : c.wrapper.inputs.length = 2 := by simpa using congrArg List.length c.layout.1
  change Delivered _ _ _ _ _ _ _ (some (ABI.fields c.wrapper _)) at returned
  unfold ABI.fields at returned
  rw [count,c.layout.2] at returned
  exact returned

end Certificate
end ViveProofs.Renderer.Views.Services.Comparison
