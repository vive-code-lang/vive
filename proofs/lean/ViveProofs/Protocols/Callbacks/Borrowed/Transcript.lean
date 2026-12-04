-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Protocols.Callbacks.Borrowed.Public

/-! Relate the public call to the verified source driver for an arbitrary synchronous borrowed-input dialogue. The source and C interpreters agree on every invocation and the selected public status and result. Address checks and word publication use the actual caller heap. -/
namespace ViveProofs.Protocols.Callbacks.Borrowed

open Vive Core Core.Reference
open Vive.Core.Reference.Library
open BorrowedCallback (Kind)
open Compiler.Rendered (Request)
open Compiler.Rendered.Callbacks.Borrowed (Certificate)
open C.Callback.Borrowed (Pointer Enough)
open Renderer.Views
open ABI (Caller Objects)
open Callbacks.Client (Written)

structure Image (k : Kind) (files : Source.Files) (req : Request) (name : String) where
  input : Checked
  checked : Compiler.fromFiles files = .ok input
  result : Certificate k req input name

def check (k : Kind) (files : Source.Files) (req : Request) (name : String) : Result (Image k files req name) :=
  match eq : Compiler.fromFiles files with
  | .error why => .error why
  | .ok g => do return ⟨g,eq,←Compiler.Rendered.Callbacks.Borrowed.certify k req g name⟩

variable (b : Image k files req name)

abbrev Image.unit := b.result.product.output.unit
abbrev Image.header := b.result.public_.header
abbrev Image.program := b.result.product.program
abbrev Image.plan := b.result.client.plan
abbrev Image.port := b.result.client.port
def Image.symbol := b.port.image.adapter.worker.name
def Image.params := b.port.names.entry k
def Image.origin := (Compiler.Rendered.Callbacks.profile b.result.product.module_ b.plan.root.visit.call.callee.decl).worker

def Replays (script : BorrowedCallback.Script k) (policy : RunPolicy) (bias : UInt64) (mem : Memory)
    (log : List (BorrowedCallback.Turn k)) (value : Option UInt64) :=
  let d := b.plan.binding.driver script policy b.plan.binding.handler.bound
  let self := BorrowedCallback.arguments k bias
  Transfer.Replays d b.program policy b.result.proc (BorrowedCallback.slots self) mem log value.isSome
    (BorrowedCallback.slots self value) (log ++ (script.journal bias).turns)

structure Incoming (lib : Helpers) (h : Caller) (m : Memory) (bias : UInt64) : Prop where
  public_ : preflight b.header lib h.addresses = some true
  arg : argument b.header.record.isSome h m.regions = some bias
  out : Objects h 1 m.regions

variable {h : Caller} {m : Memory} {cb : C.Callback.Host Pointer}

theorem Image.publishes (caller : Incoming b lib h m bias)
    (body : C.Callback.Borrowed.run b.unit n cb b.result.target b.params bias = some (C.Callback.Borrowed.answer b.origin bias value_)) :
    Written h m.regions (invoke b.unit lib n cb h m.regions) value_ := by
  have ran : call b.header b.unit n cb h m.regions = some (C.Callback.Borrowed.answer b.origin bias value_) := by
    simp only [call,caller.arg,b.result.public_.args,b.result.selected,Bind.bind,Option.bind]
    exact body
  simp only [invoke,b.result.public_.parsed,caller.public_,ran,C.Callback.Borrowed.answer,publication]
  exact written caller.out value_

theorem Image.equivalent (room : Enough b.unit n) (caller : Incoming b lib h m bias)
    (d : BorrowedCallback.Script k) (bound : C.Callback.Borrowed.Scoped bias d)
    (external_ : cb (BorrowedCallback.symbol k) [] = some (C.Callback.Borrowed.lower d).encode)
    (policy : RunPolicy) (log : List (BorrowedCallback.Turn k)) :
    let j := d.journal bias
    Replays b d policy bias m log j.result ∧
      Written h m.regions (invoke b.unit lib n cb h m.regions) j.result ∧
      C.Callback.invoke b.unit b.origin cb (C.Callback.Borrowed.machine b.unit n) bias [] none =
        some (C.Callback.Borrowed.observe bias none j) :=
  ⟨b.plan.replay (Nat.le_refl _) d bias m log,
    b.publishes caller (b.result.client.body.run room d cb bound external_),
    b.result.client.body.callback.invoke room d cb bound external_⟩

end ViveProofs.Protocols.Callbacks.Borrowed
