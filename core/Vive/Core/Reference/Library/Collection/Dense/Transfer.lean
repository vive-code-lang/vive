-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Preflight
import Vive.Core.Reference.Library.Adapter.Structure
import Vive.Core.Reference.Library.Collection.Dense.Append.Model

/-! Both dense transfers open a cursor at the cut after acquiring a
    destination with enough spare room. Append uses a cut of zero. -/
namespace Vive.Core.Reference.Library.Collection.Dense.Transfer
open Adapter Preflight

inductive Mark where | cut | len | count deriving DecidableEq
inductive Role where | src | dst | ready | head | joined | cursor deriving DecidableEq
abbrev Slot := Symbol Mark (Payload Mark Role)
abbrev Frame := Structured Mark Role
def obj (v : Role) : Slot := .object (.atom v)
def reg (v : Mark) : Slot := .word (.ref v)

structure Plan where
  src : Buffer
  dst : Buffer
  ready : Buffer
  index : UInt64
  policy : RunPolicy
  mem : Memory
  charged : Memory

def Plan.units (x : Plan) := x.src.len - x.index.toNat
def Plan.tail (x : Plan) := suffix x.src x.index.toNat
def Plan.head (x : Plan) := prefix_ x.src x.index.toNat

def Plan.values (x : Plan) : Env Mark Role where
  scalar | .cut => x.index | .len => x.src.len.toUInt64 | .count => x.units.toUInt64
  object
    | .src => box x.src
    | .dst => box x.dst
    | .ready => box x.ready
    | .cursor => Move.cursor x.head 0 x.tail
    | .head => box x.head
    | .joined => box (extend x.ready x.tail)
  policy := x.policy
  memory i := if i=0 then x.mem else x.charged
  units := x.units

abbrev Plan.env (x : Plan) := x.values.structured
abbrev world (plan : I → Plan) := fun x => (plan x).env

private theorem start (x : Plan) (f : Frame) (src : f.object? i = some (.atom .src))
    (arg : readArg (x.env.slots f) a = .ok x.index) (inside : x.index.toNat ≤ x.src.len) :
    runOp pol (x.env.slots f) m (.compactOpen j i a) =
      .ok ⟨true,x.env.slots ((f.set! i .vacant).set! j (obj .cursor)),m⟩ := by
  have held : liveAt (x.env.slots f) i = .ok (box x.src) := x.env.held src
  have bound : ¬x.src.items.size < x.index.toNat := Nat.not_lt.mpr inside
  rw [Env.put,Env.put]
  simp only [runOp,readBuffer,held,box,arg,bind,Except.bind,pure,Except.pure,if_neg bound]
  rfl

private def before := #[obj .cursor,obj .ready,.vacant]
private def after := #[.vacant,obj .joined,obj .head]
def Plan.space (x : Plan) := x.ready.len+x.tail.length ≤ x.ready.cap

variable (plan : I → Plan)
private def move (g : Move.Body_ q) (room : ∀ x, (plan x).space) :
    Summary (world plan) p (entry (world plan) q before) 1 :=
  ⟨true,after,1,⟨3,2⟩,false,fun x => by
    let v := plan x
    have runs := Move.moved (p:=p) (pol:=v.policy) (m:=v.charged) (src:=v.head) (h:=0) g (room x)
    have count : (plan x).tail.length = (plan x).units := by simp [Plan.tail,suffix,Plan.units,Capacity.State.len]
    rw [count,Nat.add_comm] at runs
    exact runs,by intro z;contradiction⟩

def reader [DecidableEq Instr] (base : Reader (world plan) p) (n : Number Mark) (b : Label)
    (arg : ∀ x, (plan x).env.number n = (plan x).index)
    (bounds : ∀ x, Valid (plan x).src)
    (order : ∀ x, position (plan x).index.toNat (plan x).src.len = b.order)
    (room : b.ok → ∀ x, (plan x).index.toNat ≤ (plan x).src.len ∧ (plan x).space) : Reader (world plan) p :=
  let loaded := observe base (.atom .src) n .len b.order
    (fun x => ⟨(plan x).src.cap,(plan x).src.items,rfl,rfl⟩)
    (by
      intro x
      change position ((plan x).env.number n).toNat (plan x).src.len.toUInt64.toNat = _
      rw [arg x,UInt64.toNat_ofNat_of_lt' (sized (bounds x))]
      exact order x)
  {loaded with
    worker q f m := do
      if h : f=before ∧ m=1 ∧ b.ok then
        let g ← body? q Move.code 1
        return h.1 ▸ h.2.1 ▸ move plan g.down (fun x => (room h.2.2 x).2)
      base.worker q f m
    primitive op f m := match op with
      | .compactOpen j i a =>
        if h : b.ok ∧ f.object? i = some (.atom .src) ∧ f.number? a = some n then
          some ⟨true,(f.set! i .vacant).set! j (obj .cursor),m,fun x =>
            start (plan x) f h.2.1 (by rw [(plan x).env.arg h.2.2,arg x]) (room h.1 x).1⟩
        else none
      | other => loaded.primitive other f m}

end Vive.Core.Reference.Library.Collection.Dense.Transfer
