-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.ABI

/-! The cooperative cancellation protocol exported by std/sync.
    A token is a nested nominal record carrying one atomic identity.
    Each operation reaches one external atomic call. -/
namespace Vive.Core.Reference.Library.Cancellation

open Dialogue

inductive Operation
  | create | clone | request | requested | check | release
  deriving DecidableEq, Repr

def Operation.named : String → Option Operation
  | "cancel_new" => some .create
  | "cancel_clone" => some .clone
  | "cancel_request" => some .request
  | "cancel_requested" => some .requested
  | "cancel_check" => some .check
  | "cancel_release" => some .release
  | _ => none

def token (d i : Nat) : Cell := .object (.tuple [.tuple [.word (.ref (d,i))]])

def Operation.inputs : Operation → Cells
  | .create => #[.vacant]
  | .clone | .requested => #[token 0 0,.vacant]
  | .request | .check | .release => #[token 0 0]

def once (sym : String) (args : Cells) (slots : Layout) (done_ : Script) :=
  Script.call (.external sym) args (.uniform slots) done_ done_

def query := once "vv_atomic_load" #[wordAt 0 0,.vacant] #[.keep 0,.word]

def Operation.script : Operation → Script
  | .create =>
    .call (.external "vv_atomic_new") #[.word (.lit 0),.vacant]
      ⟨#[.keep 0,.word],#[.keep 0,.vacant]⟩ (.done true #[token 0 1]) (.done false #[.vacant])
  | .clone =>
    once "vv_atomic_clone" #[wordAt 0 0] #[.keep 0] (.done true #[token 1 0,token 1 0])
  | .request =>
    once "vv_atomic_store" #[wordAt 0 0,.word (.lit 1)] #[.keep 0,.keep 1] (.done true #[token 1 0])
  | .requested => query (.done true #[token 1 0,wordAt 0 1])
  | .check => query (.branch ⟨.eq,.ref (0,1),.lit 0⟩ (.done true #[token 1 0]) (.done false #[token 1 0]))
  | .release => once "vv_atomic_release" #[wordAt 0 0] #[.keep 0] (.done true #[.vacant])

abbrev Operation.checked (op : Operation) (p : Checked) (q : CheckedProc) :=
  CheckedScript p q op.inputs op.script

abbrev packed (key : UInt64) : Option Value := some (.record [.record [.word key]])

def Operation.arguments (key : UInt64) : Operation → Slots
  | .create => #[none]
  | .clone | .requested => #[packed key,none]
  | .request | .check | .release => #[packed key]

abbrev source (key : UInt64) (m : Memory) (policy : RunPolicy) := Env.initial #[word key] m policy

theorem Operation.frame (op : Operation) : (source key m policy).slots op.inputs = op.arguments key := by
  cases op <;> rfl

theorem Operation.realized {op : Operation} (cert : op.checked p q) (abi : Provider.Supplies p oracle Published)
    (run : Provider.Execution p policy (Provider.recording oracle emitted) (Machine.frame q (op.arguments key)) []
      m (host,[]) stop mem (last,xs)) :
    Trace p oracle op.script (source key m policy) host xs (visible q.decl.args.length stop) mem last := by
  apply (cert.recorded abi).mp
  refine ⟨stop,?_,rfl⟩
  rw [Operation.frame]
  exact run

end Vive.Core.Reference.Library.Cancellation
