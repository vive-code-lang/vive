-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Bytes.Client
import ViveProofs.Renderer.Views.Services.Call
import ViveProofs.Renderer.Views.Services.Inputs

/-! # Standard mutable byte operations through the public C ABI

    Fill and reverse return the length of the supplied view.
    Their results specify the entire shared heap at publication.
    Fill rejects an oversized value before the first edit. -/
namespace ViveProofs.Renderer.Views.Services.Edits
open Vive Vive.Core Reference Library.Bytes
open Library.Bytes.Edit (Query)
open C.Views.Runtime (Environment Active)
open ABI (Caller)
variable {s : Supplied.Snapshot}

structure Certificate (s : Supplied.Snapshot) (root : String) (req : Compiler.Rendered.Request) (q : Query)
    (profile : Option Bool := none) where
  model : Libraries.Bytes.EditCertificate s root q
  code : Code req model.entry profile

def certify (s : Supplied.Snapshot) (root : String) (req : Compiler.Rendered.Request) (q : Query)
    (profile : Option Bool := none) : Result (Certificate s root req q profile) := do
  let model ← Libraries.Bytes.certifyEdit s root q
  return ⟨model,← Services.inspect req model.entry profile⟩

def kinds : Query → List C.Views.Kind
  | .fill => [.bytes true,.word]
  | .reverse => [.bytes true]

def valid (q : Query) (h : Caller) := q = .fill → word h 1 ≤ 255

def content (q : Query) (h : Caller) (m : Memory) : Nat → UInt8 := match q with
  | .fill => fun _ => (word h 1).toUInt8
  | .reverse => Reverse.content (Services.view h) m

def updated (q : Query) (h : Caller) (m : Memory) := Library.Bytes.paint (Services.view h) m (content q h m)

private theorem narrow (ok : (x:UInt64) ≤ 255) : x.toUInt8.toUInt64 = x := by
  rw [UInt64.le_iff_toNat_le] at ok
  apply UInt64.toNat_inj.mp
  simp only [UInt8.toNat_toUInt64,UInt64.toNat_toUInt8]
  exact Nat.mod_eq_of_lt (by change x.toNat ≤ 255 at ok; omega)

namespace Certificate
variable (c : Certificate s root req q profile) {h : Caller} {m : Memory} {env : Environment}

abbrev wrapper := c.code.header.wrapper

theorem layout : c.wrapper.inputs.map C.Views.Mode.kind = kinds q ∧ c.wrapper.outputs.length = 1 := by
  apply form (ABI.signature c.code.header.layout)
  rw [original c.code]
  cases q <;> exact c.model.worker.signature

theorem backing (ok : ABI.Operands c.wrapper h m) : ABI.Valid m (h.view 0) := by
  cases q <;> exact validView ok c.layout.1

private def input (ok : ABI.Supplied c.wrapper h m) : Edit.Request :=
  ⟨Services.view h,m,{},(word h 1).toUInt8,backed (c.backing ok.args),(h.view 0).len.toNat_lt⟩

private theorem args (ok : ABI.Supplied c.wrapper h m) (range : valid q h) :
    h.logical c.wrapper.outputs.length = Edit.args q (c.input ok) := by
  unfold ABI.Caller.logical
  rw [inputs ok.args c.layout.1,c.layout.2]
  cases q
  · change Fill.inputs _ (word h 1) = Fill.inputs _ (word h 1).toUInt8.toUInt64
    rw [narrow (range rfl)]; rfl
  · rfl

private theorem count : c.wrapper.inputs.length = (kinds q).length := by
  simpa using congrArg List.length c.layout.1

private theorem size : (Edit.output q r).size = c.model.entry.proc.decl.args.length := by
  rw [←original c.code,(ABI.signature c.code.header.layout).arity,c.count,c.layout.2]
  cases q <;> rfl

private theorem final_ (ok : ABI.Supplied c.wrapper h m) : Edit.final q (c.input ok) = updated q h m := by
  cases q <;> rfl

abbrev Publishes (env : Environment) (header : String) (macros : C.Scalar.Helpers)
    (h : Caller) (m final_ : Memory) :=
  Delivered c.code env header macros h m final_ (some [(h.view 0).len])

variable (rt : C.Views.Runtime.Checked env.clang header) (active : Active env h.bigEndian header) (macros : C.Scalar.Helpers)
include rt active

theorem edits (ok : ABI.Supplied c.wrapper h m) (range : valid q h) :
    Edited (Services.view h) m (updated q h m) (content q h m) ∧ c.Publishes env header macros h m (updated q h m) := by
  let r := c.input ok
  obtain ⟨changed,out⟩ := c.model.edits r
  have effect := resultAt rt active macros c.code out ok (c.args ok range) c.size
  rw [c.final_ ok] at effect
  change Delivered _ _ _ _ _ _ _ (some (ABI.fields c.wrapper _)) at effect
  unfold ABI.fields at effect
  rw [c.count,c.layout.2] at effect
  constructor
  · cases q <;> exact changed
  cases q <;> change Delivered _ _ _ _ _ _ _ (some [(h.view 0).len.toNat.toUInt64]) at effect
  all_goals simpa [Publishes] using effect

theorem empty (ok : ABI.Supplied c.wrapper h m) (range : valid q h) (zero : (h.view 0).len = 0) :
    c.Publishes env header macros h m m := by
  obtain ⟨e,run⟩ := c.edits rt active macros ok range
  rwa [e.empty (by simp [Services.view,ABI.viewOf,zero])] at run

omit rt active in
theorem rejected (c : Certificate s root req .fill profile) (rt : C.Views.Runtime.Checked env.clang header)
    (active : Active env h.bigEndian header) (macros : C.Scalar.Helpers) (ok : ABI.Supplied c.wrapper h m)
    (wide : ¬word h 1 ≤ 255) : Delivered c.code env header macros h m m none := by
  let w : Edit.Wide := ⟨Services.view h,word h 1,wide,{},m⟩
  have shape : h.logical c.wrapper.outputs.length = Fill.inputs w.v w.b := by
    unfold ABI.Caller.logical
    rw [inputs ok.args c.layout.1,c.layout.2]
    rfl
  have lengths : (Fill.inputs w.v w.b).size = c.model.entry.proc.decl.args.length := by
    rw [←original c.code,(ABI.signature c.code.header.layout).arity,c.count,c.layout.2]
    rfl
  exact resultAt rt active macros c.code (c.model.rejected w).1 ok shape lengths

end Certificate
end ViveProofs.Renderer.Views.Services.Edits
