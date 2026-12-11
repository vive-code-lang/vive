-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Workers.Symbolic
import Vive.C.Sync.Lock.Memory
import Vive.C.Sync.Native.Step

/-! Execute the issued C program through its vector accesses and external shared-cell requests. The ordinary label machine runs the private blocks between interactions, preserving the real caller stack and typed stages. The reply trace includes both the interaction and its physical effects. -/
namespace Vive.C.Sync.Lock

open Callback.Workers (Program Mode Slots Term Return Test symbolic concrete Algebra)
open Native (TestHead LiveHead Descriptor)

abbrev Service (α : Type := UInt64) := Nat → Request UInt64 α → Choices

def start (p : Program) (n : Nat) (sym : String) (a : Algebra W V) (params : List Mode) (args : Slots W V) :=
  (Native.boot p sym params args).bind (Native.seek p a n)


structure Engine (W V N α : Type) where
  algebra : Algebra W V
  decode : Native.Question W V → Option (Request N α)
  answer : Slots W V → Request N α → Reply N α → Option (Return W V)

namespace Engine
variable [DecidableEq N] [DecidableEq α] (d : Engine W V N α)

def post (p : Program) (s : Native.Head W V) (r : Event N α) : Option (Native.Head W V) := do
  let .pending q := s | none
  guard (d.decode q == some r.request)
  let ans ← d.answer q.args r.request r.reply
  Native.next p d.algebra (Native.cost p) q ans

def posts (p : Program) (s : Native.Head W V) (rs : List (Event N α)) := rs.foldlM (d.post p) s
end Engine

structure Step (W : Type := UInt64) (V : Type := Descriptor) (α : Type := UInt64) where
  next : Native.Head W V
  event : Event UInt64 α
  heap : Heap α
  effects : List (Effect α)

structure Outcome (W : Type := UInt64) (V : Type := Descriptor) (α : Type := UInt64) where
  value : Return W V
  journal : List (Event UInt64 α)
  heap : Heap α
  effects : List (Effect α)

def Outcome.before (one : Step W V α) (out : Outcome W V α) :=
  {out with journal := one.event :: out.journal, effects := one.effects ++ out.effects}

def finish (h : Heap α) : Native.Head W V → Option (Outcome W V α)
  | .ret r => some ⟨r,[],h,[]⟩
  | _ => none

namespace Engine
variable (d : Engine W V UInt64 α) (bytes : UInt64)

def step (p : Program) (n : Nat) (header text : String) (policy : Service α) (i : Nat) (s : Native.Head W V) (h : Heap α) :
    Option (Step W V α) := do
  let .pending q := s | none
  let act ← d.decode q
  let out ← run header text h (policy i act) act bytes
  let ans ← d.answer q.args act out.reply
  let next ← Native.next p d.algebra n q ans
  return ⟨next,⟨act,out.reply⟩,out.heap,out.effects⟩

def consume (p : Program) (n : Nat) (header text : String) (policy : Service α)
    (i : Nat) (s : Native.Head W V) (h : Heap α) : Nat → Option (Outcome W V α)
  | 0 => finish h s
  | m+1 => finish h s <|> do
      let one ← d.step bytes p n header text policy i s h
      let out ← consume p n header text policy (i+1) one.next one.heap m
      return out.before one

def execute (p : Program) (sym : String) (header text : String) (params : List Mode) (args : Slots W V)
    (service : Service α) (h : Heap α) (fuel : Nat) := do
  let s ← start p (Native.cost p) sym d.algebra params args
  d.consume bytes p (Native.cost p) header text service 0 s h fuel
end Engine

inductive IssuedAt (bytes : UInt64) (header text : String) (service : Service α) :
    Nat → Heap α → List (Event UInt64 α) → Heap α → List (Effect α) → Prop
  | nil : IssuedAt bytes header text service i h [] h []
  | more (call : run header text h (service i op) op bytes = some ⟨rsp,k,events⟩)
      (tail : IssuedAt bytes header text service (i+1) k xs last es) :
      IssuedAt bytes header text service i h (⟨op,rsp⟩::xs) last (events ++ es)

def words (a : Algebra W V) : Engine W V W W := ⟨a,decode,answer⟩
abbrev post (p : Program) (test : Option Test) := (words (symbolic test)).post p
abbrev posts (p : Program) (test : Option Test) := (words (symbolic test)).posts p
abbrev step := (words concrete).step 8
abbrev consume := (words concrete).consume 8
abbrev execute := (words concrete).execute 8
abbrev Issued := IssuedAt (α := UInt64) 8

end Vive.C.Sync.Lock
