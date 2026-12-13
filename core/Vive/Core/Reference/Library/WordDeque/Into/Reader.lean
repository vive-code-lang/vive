-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Into.Model
import Vive.Core.Reference.Library.WordDeque.Resize.Worker

/-! Disposal truncates the ring in logical order. It then releases
    the empty backing, preserving every resident's release receipts. -/
namespace Vive.Core.Reference.Library.WordDeque.Into
open Adapter
variable {α : Type} [Resident α]

inductive Mark where | head | len | cap
  deriving DecidableEq
abbrev Slot := Symbol Mark (Payload Mark Bool)
abbrev Frame := Structured Mark Bool
def zero : Slot := .word (.lit 0)
def ring (empty : Bool) : Payload Mark Bool := .tuple [.atom empty,.word (.ref .head)]
def iter : Payload Mark Bool := .tuple [ring false]

def classify (_ : Request α) := ()
abbrev Input (α : Type) [Resident α] (s : Unit) := Sample (classify (α:=α)) s
def values (x : Input α s) : Env Mark Bool where
  scalar
    | .head => x.val.deq.head.toUInt64 | .len => x.val.deq.len.toUInt64 | .cap => x.val.deq.cap.toUInt64
  object empty := if empty then (x.val.deq.retain 0).image.storage else x.val.deq.image.storage
  policy := x.val.policy
  memory | 0 => x.val.mem | 1 => settled x.val | _ => disposed x.val
  units := x.val.deq.len

abbrev env (x : Input α s) := (values x).structured
def pattern : Operation → Pattern Mark (Payload Mark Bool)
  | .construct => ⟨#[.object (ring false),.vacant],true,#[.vacant,.object (.tuple [.word (.lit 0),iter])],0⟩
  | .len => ⟨#[.object iter,.vacant,.vacant],true,#[.object iter,zero,.word (.ref .len)],0⟩
  | .discard => ⟨#[.object iter,.vacant,.vacant],true,#[.vacant,zero,zero],2⟩

private def metrics : Image.Metrics (values (α:=α) (s:=s)) false α :=
  ⟨fun x => x.val.deq.image,.ref .len,.ref .cap,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

private def args (empty : Bool) : Frame := #[.object (ring empty),zero]
private def truncate (c : Resize.Worker p proc .cut α) :
    Summary (env (α:=α) (s:=s)) p (entry env proc (args false)) 0 :=
  ⟨true,args true,1,c.cost,false,fun x => by
    let r : Offer α := ⟨{x.val with a:=0},default⟩
    have run := c.executes r
    unfold Resize.Kind.raw at run
    rw [Resize.truncate] at run
    exact run,by intro h; contradiction⟩

private theorem release (x : Input α s) (f : Frame) (h : f.object? i = some (ring true)) :
    runOp policy ((env x).slots f) (settled x.val) (.drop i) =
      .ok ⟨true,(env x).slots (f.set! i .vacant),disposed x.val⟩ := by
  let v := x.val.deq
  have held : liveAt ((env x).slots f) i = .ok (v.retain 0).owner := (env x).held h
  have empty : (v.retain 0).image.storage = (Image.empty v.cap).storage := by
    simp [Image.storage,Image.cells,Image.empty,Ring.image,Ring.len,Ring.retain]
  have gone : Reference.release (v.retain 0).owner (settled x.val) = disposed x.val := by
    rw [Ring.owner,empty,Reference.release,List.foldr_cons,List.foldr_cons,List.foldr_nil,
      Reference.release,Image.release]; rfl
  simp only [runOp,held,gone,Env.put,Env.value,bind,Except.bind,pure,Except.pure]

private def reader [DecidableEq Instr] (p : Checked) (s : Unit) : Reader (env (α:=α) (s:=s)) p where
  worker proc f m := do
    if h : m = 0 ∧ f = args false then
      let c ← Resize.raw? p proc .cut α
      return h.1 ▸ h.2 ▸ truncate c
    none
  primitive op f m := match op,m with
    | .drop i,1 =>
      if h : f.object? i = some (ring true) then some ⟨true,f.set! i .vacant,2,fun x => release x f h⟩ else none
    | op,m => metrics.effect? op f m <|> structured? values op f m

def cases_ [DecidableEq Instr] (p : Checked) (q : Operation) :
    Cases (q.spec (α:=α)) Unit Mark (Payload Mark Bool) p where
  all := [()]
  covers := by intro s; cases s; decide
  classify := classify
  world _ := env
  pattern _ := pattern q
  meaning _ _ := by cases q <;> rfl
  reader := reader p

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Certificate p proc q) :=
  if h : shape q proc then ((cases_ p q).certify? proc).map (Certificate.mk h) else none

end Vive.Core.Reference.Library.WordDeque.Into
