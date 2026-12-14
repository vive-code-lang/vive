-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Rotate.Phase

/-! Only the active directional count belongs to the loop invariant.
    The other count and the two scratch positions can hold any
    values left by the preceding iteration. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Rotate
open Adapter

inductive Mark where | input | rest | len | cap | head | count | dec | inc | prev | sum | wrapped | rotated
  deriving DecidableEq
abbrev Frame := Structured Mark Bool
abbrev Slot := Symbol Mark (Payload Mark Bool)
def lit (n : UInt64) : Slot := .word (.lit n)
def reg (n : Mark) : Slot := .word (.ref n)
def atom (b : Bool) : Slot := .object (.atom b)
def args (q : Operation) (a : Mark) (b := false) : Frame :=
  #[.object (.tuple [.atom b,.word (.ref a)]),reg .input,lit q.reverse]
def mid (q d : Operation) (b : Bool) (head : Number Mark) (k : Mark) : Frame :=
  #[.vacant,reg .input,lit q.reverse,.saved 3,.saved 4,
    if d = .left then reg k else .saved 5, if d = .right then reg k else .saved 6,
    atom b,.word head,reg .len,reg .cap,.saved 11]

def selected (q dir : Operation) := if q = dir then Mark.input else .rest
def changedHead (d : Operation) (edge : Bool) : Number Mark :=
  if d = .right then .ref .prev else if edge then .lit 0 else .ref .inc

def site (q : Operation) : Phase → Flow.Site Frame Nat
  | .start _ => ⟨0,(args q .head).enter 9,0⟩
  | .loop d _ => ⟨phasePc d,mid q d false (.ref .head) .count,0⟩
def dest (q : Operation) : Phase → Flow.Target Frame Nat
  | .start .invalid => .done ⟨false,args q .head,0⟩
  | .start .skip | .loop _ .stop => .done ⟨true,args q .head,0⟩
  | .start .full => .done ⟨true,args q .wrapped,0⟩
  | .start (.sparse _ true) => .done ⟨true,args q .rotated true,0⟩
  | .start (.sparse d false) => .more ⟨phasePc d,mid q d false (.ref .head) (selected q d),0⟩
  | .loop d (.step b) => .more ⟨phasePc d,mid q d true (changedHead d b) .dec,0⟩

def added (q : Operation) (r : Request α) : Phase → Nat
  | .start _ => r.deq.head + amount q r .left
  | .loop .left _ => r.deq.head + r.deq.len
  | .loop .right _ => r.deq.prior + r.deq.len
def bucket (q : Operation) (r : Request α) : Phase → Nat
  | .start _ => r.deq.pos (amount q r .left)
  | .loop .left _ => toPos .left r.deq
  | .loop .right _ => fromPos .right r.deq

def updated (q : Operation) (r : Request α) : Phase → Ring α
  | .start _ => q.result r | .loop d _ => one d r.deq

def values (q : Operation) (k : Phase) (x : Input α q k) : Env Mark Bool :=
  let r := request q k x
  {scalar
    | .input => r.a | .rest => (rest r).toUInt64
    | .len => r.deq.len.toUInt64 | .cap => r.deq.cap.toUInt64 | .head => r.deq.head.toUInt64
    | .count => (remaining q k x).toUInt64 | .dec => (remaining q k x-1).toUInt64
    | .inc => (r.deq.head+1).toUInt64 | .prev => r.deq.prior.toUInt64
    | .sum => (added q r k).toUInt64 | .wrapped => (bucket q r k).toUInt64
    | .rotated => (q.result r).head.toUInt64
   object b := if b then (updated q r k).image.storage else r.deq.image.storage
   policy := r.policy
   memory _ := r.mem
   saved := saved q k x
   units := k.units}
abbrev env (q : Operation) (k : Phase) := World.structured (values (α:=α) q k)

def scheme (q : Operation) : Flow.Scheme (Input α q) Mark (Payload Mark Bool) where
  world := env q
  site := site q
  target := dest q
  result := goal q
  potential := budget q

theorem selected_val (q d : Operation) (k : Phase) (x : Input α q k) :
    (env q k x).scalar (selected q d) = (amount q (request q k x) d).toUInt64 := by
  unfold selected amount
  split
  · exact UInt64.ofNat_toNat.symm
  · rfl

def view (q d : Operation) (r : Request α) (store : Value) (h n : UInt64) (scratch : Slots) : Flow.Site Slots Memory :=
  ⟨phasePc d,#[none,word r.a,word q.reverse,scratch[3]!,scratch[4]!,
    if d = .left then word n else scratch[5]!, if d = .right then word n else scratch[6]!,
    some store,word h,word r.deq.len.toUInt64,word r.deq.cap.toUInt64,scratch[11]!],r.mem⟩

theorem render (q d : Operation) (k : Phase) (x : Input α q k) (b : Bool) (h : Number Mark) (m : Mark) (slots : Slots) :
    (Flow.Site.mk (phasePc d) (mid q d b h m) 0).eval ((env q k x).withSaved slots) =
      view q d (request q k x) ((values q k x).object b) ((env q k x).number h) ((env q k x).scalar m) slots := by
  cases d <;> cases h <;> rfl

theorem present (q d : Operation) (x : Run α) :
    (scheme (α:=α) q).invariant.state ⟨_,node q d x⟩ =
      view q d x.r x.r.deq.image.storage x.r.deq.head.toUInt64 x.k.toUInt64 x.saved := by
  exact render q d (.loop d (event d x)) (node q d x) false (.ref .head) .count x.saved

theorem same_view (q d : Operation) (x : Run α) (h : x.k ≠ 0) (slots t w n) :
    view q d (x.step d h slots).r t w n slots = view q d x.r t w n slots := by
  simp [view,Run.step]

end Rotate

end Vive.Core.Reference.Library.WordDeque
