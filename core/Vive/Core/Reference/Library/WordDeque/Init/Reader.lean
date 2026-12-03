-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Init.Worker

/-! The public constructor retains the requested capacity word and
    publishes the new owner only on a successful allocation. -/
namespace Vive.Core.Reference.Library.WordDeque

namespace Init
open Adapter

private def issued (r : Request) := r.result.isSome
private abbrev Input := Sample issued
private abbrev Frame := Structured Unit Unit
private def values (x : Input s) : Env Unit Unit where
  scalar _ := x.val.capacity
  object _ := (x.val.result.getD (Ring.empty 0)).owner
  policy := x.val.policy
  memory m := if m = 0 then x.val.mem else x.val.final
private abbrev env (x : Input s) := (values x).structured

private def raw : Frame := #[.vacant,.word (.ref ())]
private def made (s : Bool) : Frame := #[if s then .object (.atom ()) else .vacant,.word (.ref ())]

private theorem granted (x : Input s) : x.val.result = if s then some (x.val.result.getD (Ring.empty 0)) else none := by
  have e : x.val.result.isSome = s := x.property
  cases h : x.val.result <;> simp only [h] at e <;> rw [←e] <;> rfl

private def summary (c : Round.Certificate p q) : Summary (env (s := s)) p (entry env q raw) 0 :=
  ⟨s,made s,1,⟨c.proof.rate*65,0⟩,false,fun x => by
    have run := c.creates x.val
    have e : x.val.result.isSome = s := x.property
    rw [e,Round.output,granted x] at run
    cases s <;> exact run,by intro h; contradiction⟩

private def reader (p : Checked) (s : Bool) : Reader (env (s := s)) p where
  worker proc f m := do
    if h : f = raw ∧ m = 0 then
      let c ← Round.certify? p proc
      return h.1 ▸ h.2 ▸ summary c
    none
  primitive := structured? values

private def pattern (s : Bool) : Pattern Unit (Payload Unit Unit) where
  args := #[.word (.ref ()),.vacant]
  ok := true
  out :=
    let payload := if s then Payload.tuple [.word (.lit 0),.atom ()] else .tuple [.word (.lit 1),.word (.lit 0)]
    #[.word (.ref ()),payload.symbol]
  final := 1

private def cases_ (p : Checked) : Cases Request.spec Bool Unit (Payload Unit Unit) p where
  all := [false,true]
  covers := by intro s; cases s <;> decide
  classify := issued
  world _ := env
  pattern := pattern
  meaning s x := by
    unfold Request.spec output
    rw [granted x]
    cases s <;> rfl
  reader := reader p

def shape (q : CheckedProc) :=
  match q.decl.args.map (fun v => (v.ty,v.live)) with
  | [(.word,true),(.named _ [],false)] => true | _ => false
structure Certificate (p : Checked) (q : CheckedProc) where
  formals : shape q
  worker : Implementation Request.spec p q

def certify? (p : Checked) (q : CheckedProc) : Option (Certificate p q) :=
  if h : shape q then ((cases_ p).certify? q).map (Certificate.mk h) else none

end Init

end Vive.Core.Reference.Library.WordDeque
