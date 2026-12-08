-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Visitor.Model

namespace Vive.Core.Reference.Library.Bytes.Visitor
open Adapter Access

/-- Distinguish the two checks before the store and the two independent
    conditions governing a possible refusal after it. -/
structure Path where
  read : Bool
  write : Bool
  refuse : Bool
  same : Bool
  deriving DecidableEq

def Path.all : List Path :=
  let bits := [false,true]
  bits.flatMap fun a => bits.flatMap fun b => bits.flatMap fun c => bits.map fun d => ⟨a,b,c,d⟩

theorem Path.covers (s : Path) : s ∈ all := by
  obtain ⟨a,b,c,d⟩ := s
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def Request.path (x : Request k) : Path := ⟨x.probe.readable,x.probe.storable,x.refuse,x.logical == x.stop⟩

inductive Local where
  | key | stop | delta | plus
  deriving DecidableEq

def Request.extra (x : Request k) : Local → UInt64
  | .key => x.logical
  | .stop => x.stop
  | .delta => x.delta
  | .plus => x.plus

abbrev Input (k : Kind) (s : Path) := Sample (@Request.path k) s
abbrev probe (x : Input k s) := x.val.probe
abbrev extra (x : Input k s) := x.val.extra
abbrev env (k s) := Access.world (probe (k := k) (s := s)) extra

def focus (k : Kind) (s : Path) : Focus (probe (k := k) (s := s)) extra :=
  ⟨.lit 0,s.read,s.write,fun _ => rfl,fun x => congrArg Path.read x.property,fun x => congrArg Path.write x.property⟩

private def fields (k : Kind) (refuse : Bool) (tag payload : Access.Slot Local) : Access.Frame Local :=
  match k with
  | .serial => #[object,reg (.local_ .key),reg (.local_ .stop),lit (if refuse then 1 else 0),tag,payload]
  | .bridge => #[object,reg (.local_ .key),tag,payload]

private abbrev environment (x : Request k) := x.probe.env x.extra

private theorem slots (x : Request k) (tag payload) :
    (environment x).slots (fields k x.refuse tag payload) =
      x.slots ((environment x).value tag) ((environment x).value payload) := by cases k <;> rfl

def pattern (k : Kind) (s : Path) : Pattern (Label Local) Unit :=
  let args := fields k s.refuse .vacant .vacant
  let result (tag : UInt64) (value : Access.Slot Local) (final := 0) := Pattern.mk args true (fields k s.refuse (lit tag) value) final
  if !s.read then result 1 (lit 11)
  else if !s.write then result 1 (lit 7)
  else if decide (k = .serial) && s.refuse && s.same then result 1 (lit 19) 1
  else result 0 (reg .value) 1

private theorem layout (x : Request k) (tag payload) (final : Nat) :
    (Pattern.mk (fields k x.refuse .vacant .vacant) true (fields k x.refuse tag payload) final).eval (environment x) =
      ⟨x.args,x.mem,x.policy,0,true,x.slots ((environment x).value tag) ((environment x).value payload),
        (environment x).memory final⟩ := by
  rw [Pattern.eval,slots,slots]
  rfl

theorem meaning (s : Path) (d : Input k s) : (pattern k s).eval (env k s d) = d.val.call := by
  obtain ⟨x,rfl⟩ := d
  change (pattern k x.path).eval (environment x) = x.call
  simp only [pattern,Request.path,Request.call,Request.out,Request.answer]
  by_cases empty : x.view.length = 0
  · have h : x.probe.readable = false := by simp [Probe.readable,Request.probe,empty]
    simp only [h,Bool.not_false,empty,↓reduceIte,layout]; rfl
  have room : 0 < x.view.length := Nat.pos_of_ne_zero empty
  have h : x.probe.readable = true := by simp [Probe.readable,Request.probe,room]
  simp only [h,Bool.not_true,Bool.false_eq_true,empty,↓reduceIte]
  by_cases wide : x.next > 255
  · have bad := UInt64.not_le.mpr wide
    have h : x.probe.storable = false := by simp [Probe.storable,Request.probe,bad]
    simp only [h,Bool.not_false,wide,↓reduceIte,layout]; rfl
  · have fit := UInt64.not_lt.mp wide
    have h : x.probe.storable = true := by simp [Probe.storable,Request.probe,fit,room,x.external]
    simp only [h,Bool.not_true,Bool.false_eq_true,wide,↓reduceIte,Request.avoid]
    split <;> rw [layout] <;> rfl

end Vive.Core.Reference.Library.Bytes.Visitor
