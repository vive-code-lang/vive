-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Callbacks.Borrowed
import ViveProofs.Protocols.Callbacks.Client.Public

/-! Interpret the supplied public wrapper over the caller’s heap. The reference input is the first word of a checked repr C struct, with its byte order supplied by the caller. It is read from the original allocation. Whenever the host makes a callback, that input is still shared and immutable. One successful result writes its eight output bytes. -/
namespace ViveProofs.Protocols.Callbacks.Borrowed

open Vive
open C.Callback (Host)
open C.Callback.Borrowed (Public Pointer)
open C.Views (Heap)
open Renderer.Views
open ABI (Caller)
open Callbacks.Client (Written)

def target (h : Caller) (ptr : Option C.Views.Location) := {h with results := fun _ => ptr}

def argument (reference : Bool) (h : Caller) (heap : Heap) : Option UInt64 :=
  match reference,h.inputs with
  | true,[.view v] => (target h v.data).read 0 heap
  | false,[.word bias] => some bias
  | _,_ => none

def publish (h : Caller) (heap : Heap) : Option UInt64 → ABI.Result
  | none => .returned (.flag false) heap
  | some word => match ABI.publish h [word] heap with
    | some after_ => .returned (.flag true) after_
    | none => .undefined

def finish (h : Caller) (heap : Heap) (ret : C.Callback.Workers.Return UInt64 C.Views.Descriptor) : ABI.Result :=
  if ret.status.code == 0 then publish h heap none
  else match ret.slots[1]?.bind (·.word?) with
    | some n => publish h heap (some n)
    | none => .undefined

abbrev Helpers := Option C.Views.Helpers

def library (clang : Bool) (text : String) (macros : C.Scalar.Helpers) : Helpers :=
  (C.Views.Runtime.Parser.library clang text).map (·.link macros)

def preflight (w : Public) (lib : Helpers) (a : C.Views.Addresses) :=
  if w.record.isNone then some true else lib.map (w.pass a)

def call (w : Public) (u : C.TranslationUnit) (n : Nat) (cb : Host Pointer) (h : Caller) (heap : Heap) := do
  let x ← argument w.record.isSome h heap
  let params ← w.params u
  C.Callback.Borrowed.run u n cb w.target params x

def invoke (u : C.TranslationUnit) (lib : Helpers) (n : Nat) (cb : Host Pointer) (caller : Caller) (heap : Heap) : ABI.Result :=
  match Public.parse u with
  | none => .undefined
  | some w =>
    match preflight w lib caller.addresses with
    | none => .undefined
    | some false => publish caller heap none
    | some true =>
      match call w u n cb caller heap with
      | none => .undefined
      | some out => finish caller heap out.returned

variable {h : Caller}

private theorem independent (dst : ABI.Objects h 1 m) : ABI.Separate h (ABI.positions 1) := by
  rintro ⟨i,k⟩ hi ⟨j,l⟩ hj same
  have ii : i=0 := by have b := (ABI.position_iff.mp hi).1; omega
  have jj : j=0 := by have b := (ABI.position_iff.mp hj).1; omega
  subst i; subst j
  obtain ⟨ptr,where_,_⟩ := dst (0,k) hi
  cases out : h.results 0 with
  | none => simp [Caller.loc,out] at where_
  | some loc =>
    have eq : loc.plus k = loc.plus l := by simpa [Caller.loc,out] using same
    have num := congrArg C.Views.Location.offset eq
    have : k=l := by change loc.offset+k = loc.offset+l at num; omega
    rw [this]

theorem written (dst : ABI.Objects h 1 heap) (v : Option UInt64) : Written h heap (publish h heap v) v := by
  cases v with
  | none => rfl
  | some n =>
    obtain ⟨final,ran,eq⟩ := ABI.publication (values := [n]) dst (independent dst)
    exact ⟨final,by rw [publish,ran],eq.read (i := 0) (by simp),eq⟩

theorem publication (val : Option UInt64) :
    finish h heap (C.Callback.Borrowed.leaf name bias val).returned = publish h heap val := by cases val <;> rfl

end ViveProofs.Protocols.Callbacks.Borrowed
