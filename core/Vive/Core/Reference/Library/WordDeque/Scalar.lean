-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Model
import Vive.Core.Reference.Library.Adapter.Parameters
import Vive.Core.Reference.Library.Adapter.Cases
import Vive.Core.Reference.Library.Adapter.Structure

/-! A scalar result consists of two word slots. The declared receiver
    and scalar inputs remain in their respective positions, except
    when a finalizer consumes the owner. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Resident
open Adapter
variable {W V : Type}
def number (x : α) := match scalar? (α:=α) with
  | none => 0 | some f => (f x).val
def payload (α : Type) [Resident α] (i : W) (v : V) : Payload W V :=
  if (scalar? (α:=α)).isSome then .word (.ref i) else .atom v
def symbol (α : Type) [Resident α] (i : W) (v : V) := (payload α i v).symbol
def loan (α : Type) [Resident α] (i : W) (v : V) : Symbol W (Payload W V) :=
  .object (.ref (payload α i v))

theorem denotes (e : Env W V) (x : α) (n : e.scalar i = number x) (h : e.object v = value x) :
    (payload α i v).value e = value x := by
  unfold payload; unfold number at n
  cases p : scalar? (α:=α)
  · exact h
  · rename_i f
    rw [p] at n
    change .word (e.scalar i) = value x
    rw [n]; exact (f x).property
theorem rendered (e : Env W V) (x : α) (n : e.scalar i = number x) (h : e.object v = value x) :
    e.structured.value (symbol α i v) = some (value x) := by
  rw [symbol,Payload.render,denotes e x n h]
theorem loaned (e : Env W V) (x : α) (n : e.scalar i = number x) (h : e.object v = value x) :
    e.structured.value (loan α i v) = some (.reference (value x)) :=
  congrArg (some ∘ Value.reference) (denotes e x n h)

def settle (xs : List α) (m : Memory) :=
  xs.foldl (fun mem x => Reference.release (value x) mem) m
theorem settle_words (xs : List UInt64) (m : Memory) : settle xs m = m := by
  change xs.foldl (fun mem x => Reference.release (.word x) mem) m = m
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,Reference.release]; exact ih
end Resident

export Adapter (Arity)
structure Offer (α : Type) [Resident α] extends Request α where
  item : α

def Ring.slot (v : Ring α) (shared : Bool) := if shared then v.view else v.owner

def Request.args (r : Request α) (shared : Bool) (n : Arity) :=
  n.frame (some (r.deq.slot shared)) (word r.a) (word r.b) none none
def Request.output (r : Request α) (n : Arity) (receiver : Option Value) (result : Option UInt64) :=
  n.frame receiver (word r.a) (word r.b) (word (if result.isSome then 0 else 1)) (word (result.getD 0))
def Request.extracted (r : Request α) (n : Arity) (receiver : Value) (result : Option α) :=
  n.frame (some receiver) (word r.a) (word r.b) (word (if result.isSome then 0 else 1))
    (some ((result.map Resident.value).getD (.word 0)))
def Request.call (r : Request α) (shared : Bool) (n : Arity) (receiver : Option Value)
    (result : Option UInt64) (m : Memory) (units : Nat) : Adapter.Call :=
  ⟨r.args shared n,r.mem,r.policy,units,true,r.output n receiver result,m⟩

def Shape (proc : CheckedProc) (shared : Bool) (arity : Arity) :=
  proc.decl.args.map (fun s => (s.ty,s.live)) = Adapter.formals (if shared then Ty.ref ty else ty) arity.size
instance (p : CheckedProc) (s : Bool) (arity : Arity) : Decidable (Shape p s arity) := inferInstanceAs (Decidable (_ = _))

structure ScalarCall (shared : Bool) (n : Arity) (spec : I → Adapter.Call) (p : Checked) (proc : CheckedProc) where
  shape : Shape proc shared n
  worker : Adapter.Implementation spec p proc

def ScalarCall.certify? {spec : I → Adapter.Call} [DecidableEq W] [DecidableEq V] (cfg : Adapter.Cases spec K W V p)
    (proc : CheckedProc) (shared : Bool) (n : Arity) : Option (ScalarCall shared n spec p proc) :=
  if h : Shape proc shared n then (cfg.certify? proc).map (ScalarCall.mk h) else none

end Vive.Core.Reference.Library.WordDeque
