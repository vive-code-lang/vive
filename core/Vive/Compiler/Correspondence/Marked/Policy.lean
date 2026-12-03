-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Protocol
import Vive.Compiler.Correspondence.SignedWord
import Vive.Surface.Ownership.Model

/-!
# Ordinary marked failure and the trap continuation

A pending duty contains the value of the owner, its designated operation
and the policy at the binding. A finalizer takes the owner on both normal
exits. An ordinary error can be replaced by a refused terminal's error
if its binding says `replace`. Both policies check the active terminal
payload. A bad payload changes the continuation to a trap. The remaining
trap terminals still receive their owners and their results are discarded.
-/

namespace Vive.Compiler.Correspondence.Marked
open Core Reference
open Vive.Surface.Ownership (FailurePolicy)

structure Domain where
  lower : UInt64
  upper : UInt64
  signed : Bool
  deriving Repr

def Domain.natural (lo hi : UInt64) : Domain := ⟨lo,hi,false⟩
def Domain.integer (lo hi : Int) : Domain := ⟨SignedWord.bound lo,SignedWord.bound hi,true⟩

def Domain.ordered (d : Domain) (w : UInt64) := if d.signed then SignedWord.bias w else w

def Domain.operand (d : Domain) (v : Atom) :=
  if d.signed then Atom.apply .xor v (.literal SignedWord.sign) else v

theorem Domain.operand_value (d : Domain) (val : Atom.value env v = some (.word w)) :
    (d.operand v).value env = some (.word (d.ordered w)) := by
  cases eq : d.signed <;> simp only [operand, ordered, eq, Bool.false_eq_true, if_false, if_true]
  · exact val
  · exact Atom.binary_value val rfl

def Domain.select (d : Domain) (test : Test → (Bool → α) → α) (v : Atom) (yes no : α) : α :=
  let v := d.operand v
  let checked := if d.upper = UInt64.ofNat (2^64 - 1) then yes
    else test ⟨.le, v, .literal d.upper⟩ fun b => if b then yes else no
  if d.lower = 0 then checked
  else test ⟨.le, .literal d.lower, v⟩ fun b => if b then checked else no

def Domain.guard (d : Domain) := d.select Protocol.test

/-- A provider can return a word or represent a singleton by its exit bit. -/
inductive Payload where
  | slot (i : Nat)
  | singleton (w : UInt64)
  deriving Repr

def Payload.atom (index : Nat) : Payload → Atom
  | .slot i => .reply index i
  | .singleton w => .literal w

structure Scalar where
  payload : Payload
  bounds : Domain
  deriving Repr

structure Finalizer where
  name : Target
  input : Nat
  success : Scalar
  refusal : Scalar
  deriving Repr

def Finalizer.output (f : Finalizer) (ok : Bool) := if ok then f.success else f.refusal

structure Duty where
  owner : Atom
  finish : Finalizer
  policy : FailurePolicy
  deriving Repr

/-- A resident has an intrinsic release at its lexical exit. It carries
the current error over the release without a provider payload. -/
def Duty.release (v : Atom) : Duty :=
  let ok : Scalar := ⟨.singleton 0,.natural 0 0⟩
  ⟨v,⟨.release,0,ok,ok⟩,.keep⟩

def Duty.actual (d : Duty) : List Binding := [⟨d.finish.input, d.owner⟩]

inductive Encoding where
  | flat (padding : Nat)
  | stored
  deriving Repr

structure Ports where
  tag : Nat
  payload : Nat
  encoding : Encoding
  deriving Repr

def Ports.scalar (tag : Nat) : Ports := ⟨tag,tag+1,.flat 0⟩

private def tagWord (success : Bool) : UInt64 := if success then 0 else 1

def Ports.outputs (out : Ports) (success : Bool) (value : Atom) : List Binding :=
  match out.encoding with
  | .stored => [⟨out.tag,.alternative (tagWord success) value⟩]
  | .flat n =>
    ⟨out.tag,.literal (tagWord success)⟩ :: ⟨out.payload,value⟩ ::
      (List.range n).map fun i => ⟨out.payload+1+i,.literal 0⟩

/-- A single active payload is encoded in a nominal alternative or
as a tag and a value followed by zeroed inactive lanes. -/
def Ports.Written (p : Ports) (ok : Bool) (v : Option Value) (out : Slots) : Prop :=
  match p.encoding with
  | .stored => out[p.tag]! = v.map (fun a => .record [.word (tagWord ok),a])
  | .flat n => out[p.tag]! = some (.word (tagWord ok)) ∧ out[p.payload]! = v ∧
    ∀ i < n, out[p.payload+1+i]! = some (.word 0)

theorem Ports.written (p : Ports) (valid : Fits env (p.outputs ok v) out) :
    p.Written ok (v.value env) out := by
  cases h : p.encoding <;> simp [Fits,outputs,Written,h,Atom.value] at valid ⊢ <;> assumption

/-- A trap takes the refusing Core exit. A represented error is an ordinary
successful Core exit with tag 1, even for a payload of zero. -/
inductive Failure (α : Type) where
  | trap
  | error (payload : α)
  deriving Repr

def Failure.publish (out : Ports) : Failure Atom → Protocol
  | .trap => .returns false []
  | .error payload => .returns true (out.outputs false payload)

def choose (policy : FailurePolicy) (success : Bool) (prior value : α) : α :=
  match policy, success with
  | .replace, false => value
  | _, _ => prior

/-- Pending duties are innermost first. Each response can only determine
the error carried to the remainder of the list. -/
def settle (out : Ports) (index : Nat) (pending : List Duty) (failure : Failure Atom) : Protocol :=
  match pending with
  | [] => failure.publish out
  | d :: tail => .call d.finish.name d.actual fun ok =>
    let trapped := settle out (index+1) tail .trap
    match failure with
    | .trap => trapped
    | .error prior =>
      let s := d.finish.output ok
      let payload := s.payload.atom index
      s.bounds.guard payload (settle out (index+1) tail (.error (choose d.policy ok prior payload))) trapped

structure Acquire where
  name : String
  inputs : List Binding
  output : Nat
  error : Scalar
  finish : Finalizer
  policy : FailurePolicy
  deriving Repr

def Acquire.duty (a : Acquire) (index : Nat) : Duty :=
  ⟨.reply index a.output, a.finish, a.policy⟩

def Acquire.refused (a : Acquire) (out : Ports) (index : Nat) (pending : List Duty) : Protocol :=
  let payload := a.error.payload.atom index
  a.error.bounds.guard payload
    (settle out (index+1) pending (.error payload))
    (settle out (index+1) pending .trap)

/-- Each successful acquisition pushes its own value and policy. On
refusal the failed acquisition supplies the error and adds no duty. -/
def acquire (out : Ports) (index : Nat) (pending : List Duty) (scopes : List Acquire)
    (body : Nat → List Duty → Protocol) : Protocol :=
  match scopes with
  | [] => body index pending
  | a :: tail => .call a.name a.inputs fun ok =>
    if ok then acquire out (index+1) (a.duty index :: pending) tail body
    else a.refused out index pending

end Vive.Compiler.Correspondence.Marked
