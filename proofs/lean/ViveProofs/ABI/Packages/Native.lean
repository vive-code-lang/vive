-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Packages
import ViveProofs.ABI.Packages.Emission
import ViveProofs.ABI.Packages.Expressions
import ViveProofs.ABI.Tuple.Publication
import ViveProofs.Renderer.Shared.Tuple

/-!
# Preflight in a rendered package host

Read the wrapper in the actual C translation unit. Its result pointers
and all incoming words have the declared arity. Compare the parsed tag
and scalar expressions with the nominal entry contract, and the range
checks with the footprint of every result. Every guard precedes the
worker invocation and the stores through the caller’s pointers.
-/
namespace ViveProofs.ABI.Packages
open Vive.Compiler
open ValueABI
open Vive.C.Scalar
open Vive.Surface.Package (memberName)

def Host.schema (c : Host types m n request recipe) :
    PackageInput types (memberName m.package m.name n) recipe.entryRanges :=
  { c.input.schema with rules := (c.stored.trans c.requested).trans c.input.schema.rules }

structure Emitted (c : Host types m n request recipe) (header : Bool := false) where
  output : ValueABI.Shape
  result : Describes types c.schema.fn.result output
  product : Package.NativeProduct
  rendered : Package.render recipe = .ok product
  unit : Vive.C.TranslationUnit
  code : Vive.Core.Native.HostABI.Wrapper
  located : location product header = some (unit,code)
  image : Tuple.Image code.code request.symbol false c.schema.shape.width output.width
    (recipe.entryRanges.map GuardC.rejects)

private def readSite (c : Host types m n request recipe) (header : Bool)
    (product : Package.NativeProduct) (rendered : Package.render recipe = .ok product) :
    Except String (Emitted c header) := do
  let ⟨output,result⟩ ← reader types c.schema.fn.result
  match located : location product header with
  | none => throw "missing the selected host adapter"
  | some (unit,code) =>
    let image ← Tuple.inspect code.code request.symbol false c.schema.shape.width output.width
      (recipe.entryRanges.map GuardC.rejects)
    return ⟨output,result,product,rendered,unit,code,located,image⟩

def emit (c : Host types m n request recipe) (header := false) : Except String (Emitted c header) := do
  let ⟨product,rendered⟩ ← Vive.Core.Result.attach (Package.render recipe)
  readSite c header product rendered

namespace Emitted
variable {c : Host types m n request recipe}

def atHeader (p : Emitted c) := readSite c true p.product p.rendered

theorem built (p : Emitted c) : p.product.host? = some p.code ∧ p.unit = p.product.unit := by
  obtain ⟨w,found,same⟩ := Option.map_eq_some'.mp (show p.product.host?.map _ = _ from p.located)
  obtain ⟨left,right⟩ := Prod.mk.inj same
  exact ⟨right ▸ found,left.symm⟩

theorem external_header (p : Emitted c) (no : p.product.inline? = none) :
    p.product.header = some p.code.publicHeader := by
  simp [Package.NativeProduct.header,p.built.1,no]

theorem embedded_header (p : Emitted c) (found : p.product.inline? = some embedded) :
    p.product.header = some (p.code.publicHeader ++ embedded.definition) ∧
      embedded.wrapper.code ∈ embedded.unit.definitions := by
  exact ⟨by simp [Package.NativeProduct.header,p.built.1,found],
    (embedded_included recipe c.selected.2.1 p.rendered found).2⟩

variable {header : Bool} (p : Emitted c header)
include p

theorem definition : p.code.code ∈ p.unit.definitions ∧ Parser.Tuple.parse p.code.code = some p.image.adapter :=
  ⟨at_location recipe c.selected.2.1 p.rendered p.located, p.image.parsed⟩

theorem admission (w : Words) :
    admitted (p.image.adapter.lookup (Tuple.args w c.schema.shape.width)) p.image.adapter.checks =
      some ((c.schema.shape.plan 0).run w) := by
  rw [p.image.shape.checks]
  exact GuardC.admission c.schema (fun _ inside => Tuple.Shape.read p.image.shape inside)

theorem preflight (w : Words) (input : Contracts.supplied w a c.schema.shape.width) :
    admitted (p.image.adapter.lookup (Tuple.args w c.schema.shape.width)) p.image.adapter.checks =
      some (!recipe.entryRanges.any (fun r => !(r.accepts a))) := by
  rw [p.admission]
  apply congrArg some
  apply Bool.eq_iff_iff.mpr
  rw [Bool.not_eq_true', c.schema.checked input, c.schema.shape.plan_iff c.schema.parameters.valid]

/-- Invalid tags, active scalar encodings, padding or destination
geometry refuse before any worker step, even with zero worker fuel. -/
theorem rejected (calls : p.image.adapter.Calls worker)
    (bad : ¬c.schema.shape.legal w 0 ∨ ¬Tuple.DestinationsOK p.image.adapter dst) :
    p.image.adapter.invoke worker (Tuple.args w c.schema.shape.width) dst caller fuel p.unit.definitions =
      .returned false none caller := by
  unfold TupleAdapter.invoke TupleAdapter.start
  rw [if_pos calls,p.admission]
  cases raw : (c.schema.shape.plan 0).run w with
  | false => exact Tuple.Shape.refused p.image.shape
  | true =>
    have ok := (c.schema.shape.plan_iff c.schema.parameters.valid).mp raw
    have no := bad.resolve_left (fun h => h ok)
    have deny := mt (Tuple.range_decision _ p.image.shape.ranges).mp no
    simp only [if_neg deny]
    exact Tuple.Shape.refused p.image.shape

/-- Every admissible input reaches the worker supplied by the
declared linkage, with the raw arguments in order. -/
theorem entered (calls : p.image.adapter.Calls worker) (ok : c.schema.shape.legal w 0)
    (ranges : Tuple.DestinationsOK p.image.adapter dst) :
    let xs := Tuple.args w c.schema.shape.width
    p.image.adapter.invoke worker xs dst caller fuel p.unit.definitions =
      p.image.adapter.finish dst caller (Program.inUnit p.unit.definitions worker fuel (worker.storage xs)) := by
  have good := (c.schema.shape.plan_iff c.schema.parameters.valid).mpr ok
  have pass := (Tuple.range_decision _ p.image.shape.ranges).mpr ranges
  simp only [TupleAdapter.invoke,TupleAdapter.start,if_pos calls,p.admission,good,if_pos pass,Renderer.Shared.Tuple.work_eq calls]

/-- Once the worker returns successfully with every result word
initialized, the caller observes those exact words in order. -/
theorem publishes (calls : p.image.adapter.Calls worker) (ok : c.schema.shape.legal w 0)
    (ranges : Tuple.DestinationsOK p.image.adapter dst) (objects : Tuple.Objects p.image.adapter dst caller)
    (ran : Program.inUnit p.unit.definitions worker fuel (worker.storage (Tuple.args w c.schema.shape.width)) = .returned true work)
    (f : Nat → Int) (ready : ∀ j < p.output.width, TupleAdapter.read work (c.schema.shape.width+j) = some (f j)) :
    Tuple.Delivered false dst ((List.range p.output.width).map f) caller
      (p.image.adapter.invoke worker (Tuple.args w c.schema.shape.width) dst caller fuel p.unit.definitions) := by
  have h := Tuple.delivered p.image.adapter (work := work) objects ranges f
    (by simpa only [p.image.shape.outputs,Tuple.Shape.arity p.image.shape] using ready)
  rw [p.image.shape.resultStyle,p.image.shape.outputs] at h
  rw [p.entered calls ok ranges,ran]
  exact h

end Emitted
end ViveProofs.ABI.Packages
