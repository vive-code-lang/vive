-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Inputs
import ViveProofs.ABI.Tuple.Optimization
import ViveProofs.Exports.Emission

/-!
# The public native export action for a Surface value

The input reader and the actual export action select the same graph
and prepare the same callable. The returned C unit supplies the whole
public definition and the worker it invokes. Check the definition
against the original graph directly or via optimizer correspondence.
-/
namespace ViveProofs.ABI.Inputs
open Vive.Compiler.ValueABI
open Vive.Core

def Request.native (r : Request) (siblings : List String) : Vive.Compiler.Rendered.Request := {
  symbol := r.symbol, symbols := r.symbol :: siblings, policy := r.policy,
  options := { optimizer := r.options, valueRoots := if r.byValue then [r.symbol] else [] } }

variable {r : Request}

abbrev Prepared.Result (p : Prepared env fn source r) (siblings : List String) :=
  Rendered.Witness p.layout p.graph p.callable.lowering.graph r.name r.byValue
    ((r.native siblings).emit source r.name)

def Prepared.render (p : Prepared env fn source r) (siblings : List String := []) :
    Vive.Core.Result (Prepared.Result p siblings) :=
  Rendered.verify p.layout p.graph p.callable.lowering.graph r.name r.byValue
    ((r.native siblings).emit source r.name)

private theorem Request.prepares (r : Request) :
    (r.native siblings).prepare graph r.name = r.prepare graph := by
  unfold Vive.Compiler.Rendered.Request.prepare Request.prepare Request.native
  by_cases value : r.byValue <;> simp [value,Vive.Compiler.Rendered.Request.embedded]

/-- The callable and original graph are the ones used when issuing
the product that the reader inspected. -/
theorem Prepared.origin (p : Prepared env fn source r) (w : p.Result siblings) :
    ViveProofs.Exports.Emission (r.native siblings) source p.graph r.name p.callable w.product := by
  obtain ⟨names,selected⟩ := p.selected
  simp only [Request.select,Surface.RootSelection.cached_eq, ite_self] at selected
  obtain ⟨_,_,_,chosen,issued⟩ := ViveProofs.Exports.emission w.emitted
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Except.ok.inj (chosen.symm.trans selected))
  have fresh := issued.prepared
  rw [r.prepares,p.prepared] at fresh
  cases Except.ok.inj fresh
  exact issued

end ViveProofs.ABI.Inputs
