-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Window
import Vive.Core.Reference.Library.WordDeque.Scalar
import Vive.Core.Reference.Library.Adapter.Structure

/-! S-LOAN-003. Successful acquisition produces a half-open window
    anchored to the retained parent view. A scoped caller observes
    the length and ends the role in its successful match arm. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Acquire
open Adapter

inductive Operation where | iter | range
  deriving DecidableEq
def Operation.name : Operation → String | .iter => "iter" | .range => "range"
def Operation.all : List Operation := [.iter,.range]
def Operation.arity : Operation → Arity | .iter => .zero | .range => .two
def Operation.window (r : Request α) : Operation → Window
  | .iter => Window.whole r.deq | .range => ⟨r.a.toNat,r.b.toNat⟩
def Operation.valid (q : Operation) (r : Request α) :=
  let w := q.window r
  w.first ≤ w.stop ∧ w.stop ≤ r.deq.len
instance (q : Operation) (r : Request α) : Decidable (q.valid r) := inferInstanceAs (Decidable (_ ∧ _))
def Operation.role (q : Operation) (r : Request α) := if q.valid r then some (q.window r) else none
def Operation.seen (q : Operation) (r : Request α) := (q.role r).map (fun w => w.left.toUInt64)
def Operation.result (q : Operation) (r : Request α) := (q.role r).map fun w => w.token r.deq

theorem Operation.inside {q : Operation} {r : Request α} (h : q.role r = some w) :
    w = q.window r ∧ w.Valid r.deq := by
  unfold role at h
  split at h
  · rename_i yes
    cases h
    exact ⟨rfl,yes.1,yes.2⟩
  · contradiction

theorem accepted (q : Operation) (r : Request α) : (q.role r).isSome ↔ q.valid r := by
  by_cases h : q.valid r <;> simp [Operation.role,h]

@[simp] theorem whole (r : Request α) : Operation.iter.role r = some (Window.whole r.deq) := by
  simp [Operation.role,Operation.valid,Operation.window,Window.whole]

theorem range (r : Request α) :
    Operation.range.role r = if r.a.toNat ≤ r.b.toNat ∧ r.b.toNat ≤ r.deq.len then some ⟨r.a.toNat,r.b.toNat⟩ else none := rfl

def Operation.params (v a b out : β) : Operation → Array β
  | .iter => #[v,out] | .range => #[v,a,b,out]
def Operation.args (q : Operation) (r : Request α) := q.params (some r.deq.view) (word r.a) (word r.b) none
def Operation.out (q : Operation) (r : Request α) := q.params (some r.deq.view) (word r.a) (word r.b) (q.result r)

def Operation.spec (q : Operation) (raw : Bool) (r : Request α) : Call :=
  if raw then ⟨q.args r,r.mem,r.policy,0,(q.role r).isSome,q.out r,r.mem⟩
  else r.call true q.arity (some r.deq.view) (q.seen r) r.mem 0

def Operation.formals (q : Operation) :=
  [(Ty.ref ty,true)] ++ List.replicate q.arity.size (Ty.word,true) ++ [(Window.ty,false)]
structure Provider (p : Checked) (q : Operation) (proc : CheckedProc) where
  decl : proc.decl.args.map (fun s => (s.ty,s.live)) = q.formals
  worker : Implementation (q.spec (α:=UInt64) true) p proc
abbrev Observer (p : Checked) (q : Operation) (proc : CheckedProc) := ScalarCall true q.arity (q.spec (α:=UInt64) false) p proc

end Acquire

end Vive.Core.Reference.Library.WordDeque
