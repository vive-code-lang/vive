-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Capture
import Vive.Core.Native.ObjectC.Profile
import Vive.C.Objects.Inference

namespace Vive.Core.Native.ObjectC
open C.Objects (Worker)
open C.Objects.Declarations (registry Table)
open Reference (Value Memory)

structure Index (unit : C.TranslationUnit) where
  workers : C.Objects.Index unit.definitions
  headers : Table
  current : C.Objects.Declarations.prepare unit.declarations = headers

def prepare (u : C.TranslationUnit) : Index u :=
  ⟨C.Objects.prepare u.definitions,C.Objects.Declarations.prepare u.declarations,rfl⟩

/-- A statement with its declaration and operand bindings in the
    actual translation unit. The independent C reader derives its
    execution context from the type tokens in the supplied source. -/
structure Linked (e : Emitter) (u : C.TranslationUnit) (symbol : String) (pc : Nat) (op : Op) (y n : Nat)
    extends Captured e u.definitions symbol pc op y n where
  frame : Worker
  selected : C.Objects.locate u.definitions symbol = some frame
  physical : ABI.Profile (C.Objects.Declarations.prepare u.declarations) frame e op
  program : C.Objects.sourceCommand u symbol (C.label pc) = some emitted.certificate.command

def link (index : Index u) (symbol : String) (e : Emitter) (pc : Nat) (op : Op) (y n : Nat) :
    Result (Linked e u symbol pc op y n) := do
  let captured ← capture index.workers symbol e pc op y n
  match found : index.workers.get C.Scalar.Worker.name symbol with
  | none => throw s!"missing parsed worker {symbol}"
  | some w =>
    let some physical := ABI.profile index.headers w e op | throw "missing C layout assertions or operand declaration"
    if ready : C.Objects.operation index.headers.objects w (C.label pc) = some captured.emitted.certificate.command then
      have sel := (uniqueIndex index.workers).symm.trans found
      have ordered : C.Objects.sourceCommand u symbol (C.label pc) = some captured.emitted.certificate.command := by
        rw [C.Objects.sourceCommand,sel]
        rw [←index.current] at ready
        exact ready
      return ⟨captured,w,sel,index.current.symm ▸ physical,ordered⟩
    else throw "object access does not match its C type declarations"

variable {e : Emitter} {u : C.TranslationUnit} {sym : String} {pc : Nat} {op : Op} {y n : Nat}

theorem Linked.run (b : Linked e u sym pc op y n) (m : Memory) (env : C.Objects.Inputs Value) :
    C.Objects.step u sym (C.label pc) env m.regions = b.emitted.certificate.run env m := by
  unfold C.Objects.step Certificate.run C.Objects.execText
  rw [b.program,b.emitted.certificate.recovered]

/-- The target step takes the emitted C unit, symbol, label and
    incoming C values. Its layout comes from the C declarations. -/
theorem Linked.exec (b : Linked e u sym pc op y n) (inputs : Operands (ScalarC.homes e) env slots m op) :
    Paired policy (ScalarC.homes e) (C.label y) (C.label n) slots m op
      (C.Objects.step u sym (C.label pc) env m.regions) := by
  rw [b.run]
  exact b.emitted.exec inputs

theorem Linked.names (b : Linked e u sym pc (.project dst src idx pr) y n)
    (d : Reference.ObjectCodec.Declaration (types e) dst src pr) :
    ABI.labels (registry u.declarations) (e.layout.ctype d.outer) (pr.path.map ABI.alias) = some d.route.fields :=
  b.physical.aliases.names d

theorem Linked.projection (b : Linked e u sym pc (.project dst src idx pr) y n)
    (d : Reference.ObjectCodec.Declaration (types e) dst src pr) (hit : j < pr.count) :
    let reg := registry u.declarations
    ∃ name, ABI.path reg (e.layout.ctype d.outer) (d.route.indices j) = some (name,pr.offset+j*pr.layout.size) ∧
      ABI.Physical reg name d.element := ABI.Description.projected b.physical.description d hit

/-- A successful projection exposes its exact source route
    simultaneously in the semantic value, parsed C declaration
    and descriptor produced by the C step. -/
theorem Linked.projected (b : Linked e u sym pc (.project dst src idx pr) y n)
    (typed : ((types e).ty dst).isTypedView)
    (at_ : Addressed e env src idx v i) (region : Resident m v pr.parent.layout.size)
    (value : Reference.ObjectCodec.ValueAt pr.parent m (logical v) i.toNat root) :
    ∃ (d : Reference.ObjectCodec.Declaration (types e) dst src pr), ∃ loc child,
      (ScalarC.homes e).place dst = some loc ∧ Lens d.resolution m v i root child ∧
      C.Objects.step u sym (C.label pc) env m.regions = some (C.Objects.assign m.regions (C.label y) loc (.descriptor child)) ∧
      ABI.labels (registry u.declarations) (e.layout.ctype d.outer) (pr.path.map ABI.alias) = some d.route.fields ∧
      ∀ j < pr.count, ∃ name, ABI.path (registry u.declarations) (e.layout.ctype d.outer) (d.route.indices j)
        = some (name,pr.offset+j*pr.layout.size) ∧ ABI.Physical (registry u.declarations) name d.element := by
  obtain ⟨d,loc,child,placed,lens,ran⟩ := (b.emitted.certificate.projected typed at_ region).mpr value
  exact ⟨d,loc,child,placed,lens,(b.run m env).trans ran,b.names d,fun _ hit => b.projection d hit⟩

/-- A byte descriptor uses the C field's exact offset and full extent. -/
theorem Linked.projectedBytes (b : Linked e u sym pc (.project dst src idx pr) y n)
    (bytes : ((types e).ty dst).isByteView)
    (at_ : Addressed e env src idx v i) (region : Resident m v pr.parent.layout.size)
    (value : Reference.ObjectCodec.ValueAt pr.parent m (logical v) i.toNat root) :
    ∃ (d : Reference.ObjectCodec.ByteDeclaration (types e) dst src pr), ∃ loc child name,
      (ScalarC.homes e).place dst = some loc ∧ logical child = Reference.ObjectCodec.projection pr (logical v) i.toNat ∧
      C.Objects.step u sym (C.label pc) env m.regions = some (C.Objects.assign m.regions (C.label y) loc (.descriptor child)) ∧
      ABI.labels (registry u.declarations) (e.layout.ctype d.outer) (pr.path.map ABI.alias) = some d.fields ∧
      ABI.path (registry u.declarations) (e.layout.ctype d.outer) d.fields = some (name,pr.offset) ∧
      ABI.Physical (registry u.declarations) name d.member := by
  obtain ⟨d⟩ := Reference.ObjectCodec.byteDeclaration bytes b.emitted.certificate.typed
  obtain ⟨loc,child,placed,window,ran⟩ := b.emitted.certificate.publishes at_ region value
  have aliases := b.physical.aliases
  simp only [ABI.Nominal,d.input] at aliases
  have parent := b.physical.description.parent d.input
  obtain ⟨name,path,physical⟩ := parent.route d.resolution.position
  exact ⟨d,loc,child,name,placed,window,(b.run m env).trans ran,
    aliases.trans (ABI.selectedNames d.resolution.names),path,physical⟩

end Vive.Core.Native.ObjectC
