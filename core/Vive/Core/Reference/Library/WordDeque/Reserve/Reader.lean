-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Reserve.Policy.Reader

/-! Bind the exact and geometric reserve operations to a proved
    worker and publish the original request with its singleton result. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Reserve
open Adapter

inductive Operation where | reserve | exact
  deriving DecidableEq
def Operation.all : List Operation := [.reserve,.exact]
def Operation.name : Operation → String | .reserve => "reserve" | .exact => "reserve_exact"
def Operation.exactly (q : Operation) := q == .exact
def Operation.result (q : Operation) (r : Request α) := Reserve.result r q.exactly

def params (v : Ring α) (r : Request α) := #[some v.owner,word r.a]
def Operation.spec (q : Operation) (raw : Bool) (r : Request α) : Call :=
  let o := q.result r
  if raw then ⟨params r.deq r,r.mem,r.policy,0,o.ok,params o.deq r,o.mem⟩
  else r.call false .one (some o.deq.owner) (if o.ok then some 0 else none) o.mem 0
abbrev Certificate (p : Checked) (proc : CheckedProc) (q : Operation) := ScalarCall false .one (q.spec (α:=UInt64) false) p proc
abbrev Worker (p : Checked) (proc : CheckedProc) (q : Operation) (α : Type := UInt64) [Resident α] :=
  Implementation (q.spec (α:=α) true) p proc

private def classify (q : Operation) (r : Request α) := (q.result r).ok
private def env (x : Sample (classify (α:=α) q) s) : Env Unit Bool where
  scalar _ := x.val.a
  object k := if k then (q.result x.val).deq.owner else x.val.deq.owner
  policy := x.val.policy
  memory i := if i = 0 then x.val.mem else (q.result x.val).mem

private abbrev Frame := Template Unit Bool
private def input (q : Operation) (k : Bool) : Frame := #[.object k,.word (.ref ()),.word (.lit (Policy.flag q.exactly))]
private def summary (c : Policy.Certificate p proc α) : Summary (env (α:=α) (q:=q) (s:=s)) p (entry env proc (input q false)) 0 :=
  ⟨s,input q true,1,⟨c.proof.rate*67,0⟩,false,fun x => by
    have eq : (result x.val q.exactly).ok = s := x.property
    have run := c.reserves x.val q.exactly
    dsimp only at run; rw [eq] at run; exact run,by intro h; contradiction⟩
private def reader [DecidableEq Instr] (p : Checked) (q : Operation) (s : Bool) : Reader (env (α:=α) (q:=q) (s:=s)) p where
  worker proc f m := do
    if h : m = 0 ∧ f = input q false then
      let c ← Policy.certify? p proc
      return h.1 ▸ h.2 ▸ summary c
    none

private def pattern (raw s : Bool) : Pattern Unit Bool where
  args := if raw then #[.object false,.word (.ref ())] else #[.object false,.word (.ref ()),.vacant,.vacant]
  ok := !raw || s
  out := if raw then #[.object true,.word (.ref ())] else #[.object true,.word (.ref ()),.word (.lit (if s then 0 else 1)),.word (.lit 0)]
  final := 1

private def cases_ [DecidableEq Instr] (p : Checked) (q : Operation) (raw : Bool) : Cases (q.spec (α:=α) raw) Bool Unit Bool p where
  all := [false,true]
  covers := by intro s; cases s <;> decide
  classify := classify q
  world _ := env
  pattern := pattern raw
  meaning s x := by
    have e : (q.result x.val).ok = s := x.property
    unfold Operation.spec; dsimp only; rw [e]
    cases s <;> cases raw <;> rfl
  reader := reader p q

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Certificate p proc q) :=
  ScalarCall.certify? (cases_ p q false) proc false .one
def worker? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation)
    (α : Type := UInt64) [Resident α] : Option (Reserve.Worker p proc q α) :=
  (cases_ p q true).certify? proc

end Reserve

end Vive.Core.Reference.Library.WordDeque
