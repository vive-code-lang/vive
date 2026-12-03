-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Walk.Point
import Vive.Core.Reference.Library.Adapter.Landing

namespace Vive.Core.Reference.Library.Bytes.Walk.Symbolic
open Adapter

inductive Field where | first | count | stop | refuse | flow | guard | length
  deriving DecidableEq

def Field.limit : Field → UInt64
  | .refuse => 1
  | .flow => 2
  | .guard => 15
  | _ => 63

def Field.read (r : Request) : Field → UInt64
  | .first => r.first.val.toUInt64
  | .count => r.count.val.toUInt64
  | .stop => r.stop.val.toUInt64
  | .refuse => if r.refuse then 1 else 0
  | .flow => r.flow.val.toUInt64
  | .guard => r.guard.val.toUInt64
  | .length => r.view.length.toUInt64

theorem Field.bounded (f : Field) (r : Request) : f.read r ≤ f.limit := by
  cases f
  case length => exact Point.small r.extent
  case refuse => change (if r.refuse then (1 : UInt64) else 0) ≤ 1; split <;> decide
  all_goals
    apply UInt64.le_iff_toNat_le.mpr
    simp [read,limit]
    omega

inductive Mark where | param (f : Field) | offset | next | key | past | amount
  deriving DecidableEq
inductive Object where | parent | child
  deriving DecidableEq

def env (d : Point s) : Env Mark Object where
  scalar
    | .param f => f.read d.req
    | .offset => d.i.toUInt64
    | .next => (d.i+1).toUInt64
    | .key => d.key.toUInt64
    | .past => (d.key+1).toUInt64
    | .amount => d.amount.toUInt64
  object
    | .parent => .byteView d.req.view
    | .child => .byteView d.call.view
  policy := d.req.policy
  memory i := if i = 0 then d.mem else d.after
  saved := d.saved

abbrev Frame := Template Mark Object
abbrev Sym := Symbol Mark Object
abbrev readerEnv (s) := @env s

def num (p : Mark) : Sym := .word (.ref p)
def lit (n : UInt64) : Sym := .word (.lit n)
def arg (v : Field) := num (.param v)
def fields (tag payload : Sym) : Frame :=
  #[.object .parent,arg .first,arg .count,arg .stop,arg .refuse,arg .flow,arg .guard,tag,payload]

def input := fields .vacant .vacant

def output : Path → Frame
  | .trap => input
  | .bounds | .width => fields (lit 1) (lit 7)
  | .stopped => fields (lit 1) (lit 19)
  | _ => fields (lit 0) (arg .count)

theorem finish (d : Point s) (p : Path) : (env d).slots (output p) = d.req.slots (d.req.answer p) := by
  cases p <;> rfl

def user (tag payload : Sym) : Frame :=
  #[.object .child,num .key,arg .stop,arg .refuse,tag,payload]

def result (p : Path) : Frame := user (lit (if p.accepts then 0 else 1))
  (if p.writes then (if p = .stopped then lit 19 else num .amount) else lit 7)

theorem response (d : Point (some p)) (loan : p.lends) :
    (env d).slots (result p) = d.call.out ∧ (env d).memory (if p.writes then 1 else 0) = d.call.answer.final := by
  rw [Visitor.Request.out,d.visit loan]
  cases p <;> exact ⟨rfl,rfl⟩

/-- The summary is generated from the actual callee at the designated
    call. Its data and memory effects come from the visitor theorem. -/
private def invoke (loan : p.lends) (c : Visitor.Certificate g q .serial) :
    Summary (readerEnv (some p)) g (entry env q (user .vacant .vacant)) 0 where
  ok := true
  out := result p
  final := if p.writes then 1 else 0
  cost := c.cost
  guardOnly := false
  preflight := by intro h; contradiction
  returns d := by
    obtain ⟨out,mem⟩ := response d loan
    dsimp only
    rw [out,mem]
    exact c.exec d.call (Nat.le_refl _)

def worker (g : Checked) (s : Option Path) : Summarize (readerEnv s) g := match s with
  | none => fun _ _ _ => none
  | some p => fun q args m => do
    if h : p.lends ∧ args = user .vacant .vacant ∧ m = 0 then
      let c ← Visitor.certify? .serial g q
      return h.2.2 ▸ h.2.1 ▸ invoke h.1 c
    none

end Vive.Core.Reference.Library.Bytes.Walk.Symbolic
