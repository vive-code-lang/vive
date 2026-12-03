-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Walk.Public.Model

namespace Vive.Core.Reference.Library.Bytes.Walk.Public
open Adapter

structure Branch where
  reason : Path
  enabled : Bool
  room : Bool
  deriving DecidableEq

def Branch.all := Path.all.flatMap fun p =>
  [false,true].flatMap fun a => [false,true].map fun b => Branch.mk p a b

theorem Branch.covers (b : Branch) : b ∈ all := by
  obtain ⟨p,a,b⟩ := b
  apply List.mem_flatMap.mpr
  exact ⟨p,Path.covers p,by cases a <;> cases b <;> simp⟩

def branch (r : Request) : Branch := ⟨r.reason,r.flow.val == 1,decide (0 < r.view.length)⟩
abbrev Input (k) := Sample branch k

theorem reason (x : Input k) : x.val.reason = k.reason := congrArg Branch.reason x.property
theorem enabled (x : Input k) : (x.val.flow.val == 1) = k.enabled := congrArg Branch.enabled x.property
theorem room (x : Input k) : decide (0 < x.val.view.length) = k.room := congrArg Branch.room x.property

inductive Mark where | param (f : Symbolic.Field) | scaled | recovered
  deriving DecidableEq

def environment (r : Request) : Env Mark Unit where
  scalar
    | .param f => f.read r
    | .scaled => (scaled r).toUInt64
    | .recovered => (recovered r).toUInt64
  object _ := .byteView r.view
  policy := r.policy
  memory
    | 0 => r.mem
    | 1 => r.final
    | _ => updated r
  units := r.completed

abbrev env (k) (x : Input k) := environment x.val
abbrev Frame := Template Mark Unit
abbrev Sym := Symbol Mark Unit

def obj : Sym := .object ()
def num (n : Mark) : Sym := .word (.ref n)
def lit (n : UInt64) : Sym := .word (.lit n)
def arg (f : Symbolic.Field) := num (.param f)
def fields (tag result : Sym) : Frame :=
  #[obj,arg .first,arg .count,arg .stop,arg .refuse,arg .flow,arg .guard,tag,result]

def input := fields .vacant .vacant

def output : Path → Frame
  | .trap => input
  | .bounds | .width => fields (lit 1) (lit 7)
  | .stopped => fields (lit 1) (lit 19)
  | _ => fields (lit 0) (arg .count)

theorem finish (r : Request) (p : Path) :
    (p != .trap) = (r.answer p).isSome ∧ (environment r).slots (output p) = r.slots (r.answer p) := by
  cases p <;> exact ⟨rfl,rfl⟩

def pattern (k : Branch) : Pattern Mark Unit :=
  if (errorCode k.reason).isSome && k.enabled then
    if k.room then ⟨input,true,fields (lit 0) (num .recovered),2⟩ else ⟨input,true,fields (lit 1) (lit 7),1⟩
  else ⟨input,k.reason != .trap,output k.reason,1⟩

theorem meaning (k : Branch) (x : Input k) : (pattern k).eval (env k x) = call x.val := by
  obtain ⟨r,rfl⟩ := x
  change (pattern (branch r)).eval (environment r) = call r
  simp only [pattern,branch,call,result,final,reused,handling]
  split
  · rename_i handle
    simp only [handle,Bool.true_and]
    by_cases live : 0 < r.view.length
    · simp only [live,decide_true,↓reduceIte]; rfl
    · simp only [live,decide_false,Bool.false_eq_true,↓reduceIte]; rfl
  · rename_i no
    have off := Bool.eq_false_iff.mpr no
    simp only [off,Bool.false_and,Bool.false_eq_true,↓reduceIte,Pattern.eval,Request.result]
    obtain ⟨ok,values⟩ := finish r r.reason
    rw [ok,values]; rfl

end Vive.Core.Reference.Library.Bytes.Walk.Public
