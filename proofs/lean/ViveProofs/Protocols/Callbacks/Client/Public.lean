-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Callbacks.Lines
import ViveProofs.Protocols.Callbacks.Lines
import ViveProofs.Renderer.Views.ABI.Call
import ViveProofs.Renderer.Views.ABI.Separation
import ViveProofs.Renderer.Views.Runtime

/-! Interpret the public C function with its exact address guards and runtime helper definitions. The worker graph includes the emitted callback trampoline and the supplied C host provider. Only an accepted worker status may publish the private stage through the caller’s word pointer. -/
namespace ViveProofs.Protocols.Callbacks.Client

open Vive Core
open Compiler.Rendered.Callbacks.Lines (Kind Certificate)
open C.Callback.Lines (State)
open C.Views (Heap Descriptor Admitted)
open C.Views.Public (Wrapper)
open Renderer.Views.ABI (Caller)
open C.Callback.Workers (Cell Mode Answer)
open Renderer.Views

structure Image (k : Kind) (files : Source.Files) (req : Compiler.Rendered.Request) (root host : String) where
  program : Checked
  compiled : Compiler.fromFiles files = .ok program
  certificate : Certificate k host req program root

def check (k : Kind) (files : Source.Files) (req : Compiler.Rendered.Request) (root host : String) :
    Result (Image k files req root host) :=
  match h : Compiler.fromFiles files with
  | .error why => .error why
  | .ok g => do return ⟨g,h,← Compiler.Rendered.Callbacks.Lines.certify k host req g root⟩

def mode (v : C.Views.Mode) : Option Mode :=
  match v.kind with
  | .word => some ⟨.word,v.pointer⟩
  | .bytes false => some ⟨.bytes,v.pointer⟩
  | _ => none

def value : C.Views.Value → Option (Cell UInt64 Descriptor)
  | .word n => some (.word n)
  | .view d => some (.bytes d)
  | _ => none

def finish (w : Wrapper) (res : Answer UInt64 Descriptor) (caller : Caller) (heap : Heap) : ABI.Result :=
  if w.status.accepts res.returned.status.code then
    match (res.returned.slots.drop w.inputs.length).mapM Cell.word? with
    | none => .undefined
    | some slots => ABI.accept w caller slots heap
  else .returned (ABI.decline w) heap

def called (w : Wrapper) (text : String) (unit : C.TranslationUnit) (h : Caller) (heap : Heap) (n : Nat) := do
  let types ← w.modes.mapM mode
  let result_ : State := List.replicate w.outputs.length .vacant
  C.Callback.Lines.run text unit heap n w.target types ((←h.inputs.mapM value) ++ result_)

def invoke (text : String) (product : C.Export) (clang : Bool) (header : String) (macros : C.Scalar.Helpers)
    (h : Caller) (heap : Heap) (fuel : Nat) : ABI.Result :=
  match (C.Views.Public.lastDefinition product.unit.definitions).bind C.Views.Public.Parser.parse,C.Views.Runtime.Parser.library clang header with
  | some w,some lib =>
    if h.inBounds w.bounds && C.Views.allowed h.addresses w.grouped w.tests (lib.link macros) then
      match called w text product.unit h heap fuel with
      | none => .undefined
      | some result => finish w result h heap
    else .returned (ABI.decline w) heap
  | _,_ => .undefined

def delivered (w : Wrapper) (h : Caller) (heap : Heap) : Option UInt64 → ABI.Result
  | none => .returned (.flag false) heap
  | some n => ABI.accept w h [n] heap

def Written (h : Caller) (heap : Heap) (result : ABI.Result) : Option UInt64 → Prop
  | none => result = .returned (.flag false) heap
  | some n => ∃ final, result = .returned (.flag true) final ∧ h.read 0 final = some n ∧
      ABI.Writes h [n] (ABI.positions 1) heap final

theorem written {w : Wrapper} {h : Caller} (opt : w.byValue = false) (arity : w.outputs.length = 1) (admit_ : Admitted h.addresses w.regions)
    (out : ABI.Objects h 1 heap) (val : Option UInt64) : Written h heap (delivered w h heap val) val := by
  cases val with
  | none => rfl
  | some n =>
    have valid := ABI.separate admit_ opt (arity.symm ▸ out)
    rw [arity] at valid
    obtain ⟨final,ran,eq⟩ := ABI.publication (values := [n]) out valid
    exact ⟨final,by simp [delivered,ABI.accept,opt,ran],eq.read (i := 0) (by simp),eq⟩

variable {h : Caller} {heap : Heap} (rt : C.Views.Runtime.Checked clang header) (macros : C.Scalar.Helpers)
variable (pub : Native.ViewC.Public q symbol false product)

include rt pub in
theorem rejected (no : ¬Admitted h.addresses pub.wrapper.regions) :
    invoke text product clang header macros h heap n = .returned (.flag false) heap := by
  have exact_ := pub.checks.linked (Runtime.linked rt macros) h.addresses
  simp [invoke,pub.last,pub.parsed,rt.parsed,exact_,no,ABI.decline,pub.result]

include rt pub in
theorem entered (unbounded : pub.wrapper.bounds = []) (yes : Admitted h.addresses pub.wrapper.regions)
    (ok : called pub.wrapper text product.unit h heap n = some out) :
    invoke text product clang header macros h heap n = finish pub.wrapper out h heap := by
  have pass := (pub.checks.linked (Runtime.linked rt macros) h.addresses).mpr yes
  simp [invoke,pub.last,pub.parsed,rt.parsed,pass,unbounded,Caller.inBounds,C.Objects.Public.inBounds,ok]

end ViveProofs.Protocols.Callbacks.Client
