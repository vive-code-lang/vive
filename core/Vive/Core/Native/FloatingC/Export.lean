-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Export
import Vive.C.Floating.Adapter
import Vive.Core.Native.FloatingC.Flow

/-!
# Validating the public C wrapper and its mixed scalar worker

The public adapter is located by its exported symbol, including
when a closing strict-scope marker follows it. The reader then
locates the named private worker in the same translation unit.
Its typed flow certificate covers all reachable control labels.
The wrapper has live positional inputs and one fresh output with
the declared carrier, and a primitive-using worker requires an
environment admission test at entry.
-/

namespace Vive.Core.Native.FloatingC.Export

open Vive.C.Floating (Adapter)

structure Wrapper (u : C.Export) where
  text : String
  member : text ∈ u.unit.definitions
  adapter : Adapter
  parsed : C.Floating.Parser.parseAdapter text = some adapter
  named : adapter.call.name = u.symbol

def locate? (u : C.Export) : Option (Wrapper u) :=
  u.unit.definitions.reverse.attach.findSome? fun ⟨text, member⟩ => do
    let ⟨a, parsed⟩ ← (C.Floating.Parser.parseAdapter text).attach
    if named : a.call.name = u.symbol then
      return ⟨text, List.mem_reverse.mp member, a, parsed, named⟩
    else none

abbrev Wrapper.arity (w : Wrapper u) := w.adapter.call.inputs.length

abbrev Instance (w : Wrapper u) (p : Checked) (name : String) :=
  Flow.Image p name w.adapter.call.target (.ok u.unit)

def instanceOf (w : Wrapper u) (p : Checked) (root : String) : Result (Instance w p root) := do
  let some definition := Workers.locate? u.unit w.adapter.call.target
    | throw s!"'{root}' has no complete mixed worker definition at the public call target"
  Flow.inspectImage p root w.adapter.call.target u.unit rfl definition

structure Signature (q : Proc) (arity : Nat) (result : Slot) : Prop where
  modes : q.args.map Slot.live = List.replicate arity true ++ [false]
  last : q.args[arity]? = some result
  published : q.liveOnExit true result

structure Public (p : Checked) (root : String) (u : C.Export) extends Wrapper u where
  image : Instance toWrapper p root
  called : adapter.call.Calls image.worker
  checks : adapter.call.checks = []
  guarded : adapter.strict ∨ image.primitives.isEmpty
  result : Slot
  carrier : Workers.storage result.ty = some adapter.call.result
  signature : Signature image.proc.decl toWrapper.arity result

def Wrapper.attach (w : Wrapper u) (image : Instance w p root) : Result (Public p root u) := do
  let some ⟨res, here⟩ := (image.proc.decl.args[w.arity]?).attach | throw "missing mixed scalar output"
  if h : w.adapter.call.Calls image.worker ∧ w.adapter.call.checks = [] ∧
      (w.adapter.strict ∨ image.primitives.isEmpty) ∧ Workers.storage res.ty = some w.adapter.call.result then
    if modes : image.proc.decl.args.map Slot.live = List.replicate w.arity true ++ [false] ∧ image.proc.decl.liveOnExit true res then
      return ⟨w, image, h.1, h.2.1, h.2.2.1, res, h.2.2.2, ⟨modes.1, here, modes.2⟩⟩
    else throw "expected live inputs and one published result"
  else throw "public numeric wrapper has a different call signature or preflight"

def inspect (p : Checked) (root : String) (u : C.Export) : Result (Public p root u) := do
  let some w := locate? u | throw "missing mixed scalar public definition"
  w.attach (← instanceOf w p root)

def parameters (d : Proc) (n : Nat) := (d.args.take n).map (·.ty)

structure Binding (c : Public p root product) (profile : C.Floating.Header.Profile) (text : String) where
  worker : C.Floating.Header.Binding product.unit c.image.definition.text c.image.worker profile text
  wrapper : c.adapter.strict → C.Floating.Header.Scoped product.unit c.text

def Public.withHeader? (c : Public p root product) (h : C.Floating.Header.Certificate profile text) :
    Option (Binding c profile text) := do
  let worker ← C.Floating.Header.bind? _ _ _ h
  if protected_ : c.adapter.strict → C.Floating.Header.Scoped product.unit c.text then return ⟨worker, protected_⟩ else none

end Vive.Core.Native.FloatingC.Export
