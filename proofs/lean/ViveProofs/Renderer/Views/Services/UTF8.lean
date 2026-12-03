-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.UTF8
import ViveProofs.Renderer.Views.Services.Call
import ViveProofs.Renderer.Views.Services.Inputs

/-! # Unicode validation through the native byte ABI

    The captured Surface validator and its Core implementation
    supply the scan theorem. The public C proof follows all seven
    workers in the issued unit, including the packed loads of up
    to eight octets, shifts and narrowed locals. For any admitted
    byte view, including an empty null view, validation reports
    the longest complete scalar prefix and the first error. -/
namespace ViveProofs.Renderer.Views.Services.UTF8
open Vive Vive.Core Reference
open Library.UTF8 (Operation Request Clean Exact bad next Verdict)
open C.Views.Runtime (Environment Active)
open ABI (Caller)
variable {o : Supplied.Origin} {s : Supplied.Snapshot o}

structure Certificate (s : Supplied.Snapshot o) (root : String) (req : Compiler.Rendered.Request) (op : Operation) where
  model : Libraries.UTF8.Certificate s root op
  code : Code req model.entry

def certify (s : Supplied.Snapshot o) (root : String) (req : Compiler.Rendered.Request) (op : Operation) :
    Result (Certificate s root req op) := do
  let model ← Libraries.UTF8.certify s root op
  return ⟨model,← Services.inspect req model.entry⟩

def width (op : Operation) := if op = .validate then 3 else 1

def packet (v : Verdict) : Operation → List UInt64
  | .validate => [if v.error.isNone then 0 else 1,v.used.toUInt64,(v.error.getD 0).toUInt64]
  | .valid => [if v.error.isNone then 1 else 0]

def verdict (h : Caller) (m : Memory) := Library.UTF8.scan (bytes h m) (view h).length

namespace Certificate
variable (c : Certificate s root req op) {h : Caller} {m : Memory} {env : Environment}

abbrev wrapper := c.code.header.wrapper

theorem layout : c.wrapper.inputs.map C.Views.Mode.kind = [.bytes false] ∧ c.wrapper.outputs.length = width op := by
  apply form (ABI.signature c.code.header.layout)
  rw [original c.code]
  exact c.model.worker.shape

theorem backing (ok : ABI.Operands c.wrapper h m) : ABI.Valid m (h.view 0) :=
  validView ok c.layout.1

private def request (ok : ABI.Supplied c.wrapper h m) : Request :=
  ⟨view h,m,{},(h.view 0).len.toNat_lt,backed (c.backing ok.args)⟩

abbrev Publishes (env : Environment) (header : String) (macros : C.Scalar.Helpers)
    (h : Caller) (m : Memory) (values : List UInt64) :=
  Delivered c.code env header macros h m m (some values)

variable (rt : C.Views.Runtime.Checked env.clang header) (active : Active env h.bigEndian header)
variable (macros : C.Scalar.Helpers)

include rt active in
private theorem deliver (ok : ABI.Supplied c.wrapper h m) (v : Verdict)
    (output : Libraries.ResultAt c.model.entry {} cost (op.args (request c ok)) m true (op.output (request c ok) v) m) :
    c.Publishes env header macros h m (packet v op) := by
  have args : h.inputs = [.view (h.view 0)] := inputs ok.args c.layout.1
  have count : c.wrapper.inputs.length = 1 := by rw [←ok.args.size,args]; rfl
  have src : h.logical c.wrapper.outputs.length = op.args (request c ok) := by
    unfold ABI.Caller.logical
    rw [args,c.layout.2]
    cases op <;> rfl
  have size : (op.output (request c ok) v).size = c.model.entry.proc.decl.args.length := by
    rw [←original c.code,(ABI.signature c.code.header.layout).arity,count,c.layout.2]
    cases op <;> rfl
  have reply_ := Services.resultAt rt active macros c.code output ok src size
  change Delivered _ _ _ _ _ _ _ (some (ABI.fields c.wrapper (op.output (request c ok) v).toList)) at reply_
  unfold ABI.fields at reply_
  rw [count,c.layout.2] at reply_
  cases op <;> exact reply_

include rt active in
theorem scans (ok : ABI.Supplied c.wrapper h m) :
    c.Publishes env header macros h m (packet (verdict h m) op) ∧ Exact (bytes h m) (view h).length (verdict h m) := by
  obtain ⟨result,exact_⟩ := c.model.scans (request c ok)
  exact ⟨deliver c rt active macros ok _ result,exact_⟩

theorem success (c : Certificate s root req .validate) (rt : C.Views.Runtime.Checked env.clang header)
    (active : Active env h.bigEndian header) (macros : C.Scalar.Helpers) (ok : ABI.Supplied c.wrapper h m)
    (valid : Clean (bytes h m) (view h).length) :
    c.Publishes env header macros h m [0,(view h).length.toUInt64,0] :=
  deliver c rt active macros ok ⟨(view h).length,none⟩ (c.model.success (request c ok) valid)

/-- Step zero denotes truncation. Steps 1..3 identify a malformed
    header or continuation relative to the first invalid sequence. -/
theorem failure (c : Certificate s root req .validate) (rt : C.Views.Runtime.Checked env.clang header)
    (active : Active env h.bigEndian header) (macros : C.Scalar.Helpers) (ok : ABI.Supplied c.wrapper h m)
    (invalid : ¬ Clean (bytes h m) (view h).length) :
    ∃ i k : Nat, i < (view h).length ∧ k ≤ 3 ∧ Clean (bytes h m) i ∧
      (∀ j ≤ (view h).length, Clean (bytes h m) j → j ≤ i) ∧ bad (next (bytes h m) i) ((view h).length-i) k ∧
      c.Publishes env header macros h m [1,i.toUInt64,k.toUInt64] := by
  obtain ⟨i,k,lt,small,first,longest,why,out⟩ := c.model.failure (request c ok) invalid
  exact ⟨i,k,lt,small,first,longest,why,deliver c rt active macros ok ⟨i,some k⟩ out⟩

theorem valid (c : Certificate s root req .valid) (rt : C.Views.Runtime.Checked env.clang header)
    (active : Active env h.bigEndian header) (macros : C.Scalar.Helpers) (ok : ABI.Supplied c.wrapper h m) :
    ∃ b : Bool, (b = true ↔ Clean (bytes h m) (view h).length) ∧
      c.Publishes env header macros h m [if b then 1 else 0] :=
  ⟨(verdict h m).error.isNone,Option.isNone_iff_eq_none.trans (request c ok).valid,(c.scans rt active macros ok).1⟩

end Certificate
end ViveProofs.Renderer.Views.Services.UTF8
