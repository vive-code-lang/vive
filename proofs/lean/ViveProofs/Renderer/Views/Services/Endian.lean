-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Endian
import ViveProofs.Renderer.Views.Services.Call
import ViveProofs.Renderer.Views.Services.Inputs

/-! # Variable-width byte codecs through the public C ABI

    Width admission, short views, oversized values and valid fields
    have distinct outcomes. Successful writes deposit the requested
    digits in the selected byte order and preserve the rest of the
    incoming view. The ABI publishes its result words afterward. -/
namespace ViveProofs.Renderer.Views.Services.Endian
open Vive Vive.Core Reference
open Library.Endian (Operation Request Format decode radix contents)
open C.Views.Runtime (Environment Active)
open ABI (Caller)
variable {o : Supplied.Origin} {s : Supplied.Snapshot o}

structure Certificate (s : Supplied.Snapshot o) (root : String) (req : Compiler.Rendered.Request) (fmt : Format) (op : Operation) (profile : Option Bool := none) where
  model : Libraries.Endian.Certificate s root fmt op
  code : Code req model.entry profile

def certify (s : Supplied.Snapshot o) (root : String) (req : Compiler.Rendered.Request) (fmt : Format) (op : Operation)
    (profile : Option Bool := none) : Result (Certificate s root req fmt op profile) := do
  let model ← Libraries.Endian.certify s root fmt op
  return ⟨model,← Services.inspect req model.entry profile⟩

def kinds (op : Operation) : List C.Views.Kind := .bytes (op=.write) :: .word :: if op=.read then [] else [.word]

abbrev width (h : Caller) := word h 1
abbrev data (h : Caller) := word h 2
def good (h : Caller) := 0 < (width h).toNat ∧ (width h).toNat ≤ 8
def room (h : Caller) := (width h).toNat ≤ (view h).length
def fits (h : Caller) := (data h).toNat < radix (width h).toNat
def number (fmt : Format) (h : Caller) (m : Memory) := decode fmt (bytes h m) (width h).toNat
def updated (fmt : Format) (h : Caller) (m : Memory) := Library.Endian.written fmt (view h) (data h).toNat (width h).toNat m
def digits (fmt : Format) (h : Caller) (m : Memory) := contents fmt (view h) (data h).toNat (width h).toNat m

namespace Certificate
variable (c : Certificate s root req fmt op profile) {h : Caller} {m : Memory} {env : Environment}

abbrev wrapper := c.code.header.wrapper

theorem layout : c.wrapper.inputs.map C.Views.Mode.kind = kinds op ∧ c.wrapper.outputs.length = 2 := by
  apply form (ABI.signature c.code.header.layout)
  rw [original c.code]
  cases op <;> exact c.model.worker.shape

theorem backing (ok : ABI.Operands c.wrapper h m) : ABI.Valid m (h.view 0) :=
  validView ok c.layout.1

private def input (ok : ABI.Supplied c.wrapper h m) : Request :=
  ⟨view h,{},m,width h,data h,(h.view 0).len.toNat_lt,backed (c.backing ok.args),rfl⟩

private theorem args (ok : ABI.Supplied c.wrapper h m) :
    h.logical c.wrapper.outputs.length = Library.Endian.args op (c.input ok) := by
  unfold ABI.Caller.logical
  rw [inputs ok.args c.layout.1,c.layout.2]
  cases op <;> rfl

private theorem count : c.wrapper.inputs.length = (kinds op).length := by
  simpa using congrArg List.length c.layout.1

private theorem size : (Library.Endian.frame op r tag payload).size = c.model.entry.proc.decl.args.length := by
  rw [←original c.code,(ABI.signature c.code.header.layout).arity,c.count,c.layout.2]
  cases op <;> rfl

abbrev Publishes (env : Environment) (header : String) (macros : C.Scalar.Helpers)
    (h : Caller) (m final_ : Memory) (tag value : UInt64) :=
  Delivered c.code env header macros h m final_ (some [tag,value])

variable (rt : C.Views.Runtime.Checked env.clang header) (active : Active env h.bigEndian header) (macros : C.Scalar.Helpers)
include rt active

private theorem publish (ok : ABI.Supplied c.wrapper h m)
    (out : Libraries.Endian.Publishes c.model (c.input ok) tag value final_) :
    c.Publishes env header macros h m final_ tag value := by
  have effect := resultAt rt active macros c.code out ok (c.args ok) c.size
  change Delivered _ _ _ _ _ _ _ (some (ABI.fields c.wrapper _)) at effect
  unfold ABI.fields at effect
  rw [c.count,c.layout.2] at effect
  cases op <;> exact effect

/-- The width domain is checked before interpreting the byte field.
    A domain failure returns the ABI refusal while retaining the heap. -/
theorem invalid (ok : ABI.Supplied c.wrapper h m) (bad : ¬ good h) :
    Delivered c.code env header macros h m m none :=
  resultAt rt active macros c.code (c.model.invalid (c.input ok) bad) ok (c.args ok) c.size

theorem short (ok : ABI.Supplied c.wrapper h m) (valid : good h) (small : ¬ room h) :
    c.Publishes env header macros h m m 1 0 :=
  c.publish rt active macros ok (c.model.short _ valid small)

omit rt active in
theorem wide (c : Certificate s root req fmt .write profile) (rt : C.Views.Runtime.Checked env.clang header)
    (active : Active env h.bigEndian header) (macros : C.Scalar.Helpers) (ok : ABI.Supplied c.wrapper h m)
    (valid : good h) (enough : room h) (large : ¬ fits h) : c.Publishes env header macros h m m 1 1 :=
  c.publish rt active macros ok (c.model.wide _ valid enough large)

omit rt active in
theorem read (c : Certificate s root req fmt .read profile) (rt : C.Views.Runtime.Checked env.clang header)
    (active : Active env h.bigEndian header) (macros : C.Scalar.Helpers) (ok : ABI.Supplied c.wrapper h m)
    (valid : good h) (enough : room h) :
    c.Publishes env header macros h m m 0 (number fmt h m).toUInt64 ∧ number fmt h m < 2^64 := by
  obtain ⟨out,cap⟩ := c.model.read (c.input ok) valid enough
  exact ⟨c.publish rt active macros ok out,cap⟩

omit rt active in
theorem write (c : Certificate s root req fmt .write profile) (rt : C.Views.Runtime.Checked env.clang header)
    (active : Active env h.bigEndian header) (macros : C.Scalar.Helpers) (ok : ABI.Supplied c.wrapper h m)
    (valid : good h) (enough : room h) (fit : fits h) :
    c.Publishes env header macros h m (updated fmt h m) 0 (width h) ∧
      Library.Bytes.Edited (view h) m (updated fmt h m) (digits fmt h m) := by
  obtain ⟨out,edit⟩ := c.model.write (c.input ok) valid enough fit
  exact ⟨c.publish rt active macros ok out,edit⟩

end Certificate
end ViveProofs.Renderer.Views.Services.Endian
