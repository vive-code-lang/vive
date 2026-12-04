-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Memory
import Vive.C.Sync.Native.Delivery

/-! Execute the issued C program through its vector accesses and external shared-cell requests. The ordinary label machine runs the private blocks between interactions, preserving the real caller stack and typed stages. The reply trace includes both the interaction and its physical effects. -/
namespace Vive.C.Sync.Lock

open Callback.Workers (Program Mode Slots Term Return Test symbolic concrete Algebra)
open Native (TestHead LiveHead Descriptor)
abbrev Service := Nat → Request UInt64 → Choices

def start (p : Program) (n : Nat) (sym : String) (a : Algebra W V) (params : List Mode) (args : Slots W V) :=
  (Native.boot p sym params args).bind (Native.seek p a n)

def post (p : Program) (test : Option Test) (s : TestHead) (r : Event Term) : Option TestHead := do
  let .pending q := s | none
  guard (decode q == some r.request)
  let ans ← answer q.args r.request r.reply
  Native.next p (symbolic test) (Native.cost p) q ans

def posts (p : Program) (test : Option Test) (head : TestHead) (rs : List (Event Term)) :=
  rs.foldlM (post p test) head

structure Step where
  next : LiveHead
  event : Event UInt64
  heap : Heap
  effects : List Effect

def step (p : Program) (n : Nat) (header text : String) (policy : Service) (i : Nat) (s : LiveHead) (h : Heap) : Option Step := do
  let .pending q := s | none
  let act ← decode q
  let out ← run header text h (policy i act) act
  let ans ← answer q.args act out.reply
  let next ← Native.next p concrete n q ans
  return ⟨next,⟨act,out.reply⟩,out.heap,out.effects⟩

structure Outcome where
  value : Return UInt64 Descriptor
  journal : List (Event UInt64)
  heap : Heap
  effects : List Effect

def Outcome.before (one : Step) (out : Outcome) :=
  {out with journal := one.event :: out.journal, effects := one.effects ++ out.effects}

def finish (h : Heap) : LiveHead → Option Outcome
  | .ret r => some ⟨r,[],h,[]⟩
  | _ => none

def consume (p : Program) (n : Nat) (header text : String) (policy : Service)
    (i : Nat) (s : LiveHead) (h : Heap) : Nat → Option Outcome
  | 0 => finish h s
  | m+1 => finish h s <|> do
      let one ← step p n header text policy i s h
      let out ← consume p n header text policy (i+1) one.next one.heap m
      return out.before one

def execute (p : Program) (sym : String) (header text : String) (params : List Mode) (args : Slots UInt64 Descriptor)
    (service : Service) (h : Heap) (fuel : Nat) := do
  let s ← start p (Native.cost p) sym concrete params args
  consume p (Native.cost p) header text service 0 s h fuel

inductive Issued (header text : String) (service : Service) : Nat → Heap → List (Event UInt64) → Heap → List Effect → Prop
  | nil : Issued header text service i h [] h []
  | more (call : run header text h (service i op) op = some ⟨rsp,k,events⟩)
      (tail : Issued header text service (i+1) k xs last es) :
      Issued header text service i h (⟨op,rsp⟩::xs) last (events ++ es)

end Vive.C.Sync.Lock
