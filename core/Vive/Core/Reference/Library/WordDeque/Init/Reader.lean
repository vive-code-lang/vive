-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Init.Worker
import Vive.Core.Reference.Library.Collection.Dense.Edit.Reply

/-! The public constructor retains the requested capacity word and
    publishes the new owner only on a successful allocation. -/
namespace Vive.Core.Reference.Library.WordDeque

namespace Init
open Adapter Collection.Dense.Edit

private def issued (r : Request) := r.result.isSome
private abbrev Input := Sample issued
private abbrev Frame := Structured Unit Unit
private def values (x : Input s) : Env Unit Unit where
  scalar _ := x.val.capacity
  object _ := (x.val.result.getD (Ring.empty 0)).owner
  policy := x.val.policy
  memory m := if m = 0 then x.val.mem else x.val.final
private abbrev env (x : Input s) := (values x).structured

private def frame (capacityFirst issued : Bool) : Frame :=
  fields capacityFirst (if issued then .object (.atom ()) else .vacant) (.word (.ref ()))

private theorem granted (x : Input s) : x.val.result = if s then some (x.val.result.getD (Ring.empty 0)) else none := by
  have e : x.val.result.isSome = s := x.property
  cases h : x.val.result <;> simp only [h] at e <;> rw [←e] <;> rfl

private def summary (c : Round.Certificate p q) : Summary (env (s := s)) p (entry env q (frame false false)) 0 :=
  ⟨s,frame false s,1,⟨c.proof.rate*65,0⟩,false,fun x => by
    have run := c.creates x.val
    have e : x.val.result.isSome = s := x.property
    rw [e,Round.output,granted x] at run
    cases s <;> exact run,by intro h; contradiction⟩

private def reader (p : Checked) (s : Bool) : Reader (env (s := s)) p where
  worker proc f m := do
    if h : f = frame false false ∧ m = 0 then
      let c ← Round.certify? p proc
      return h.1 ▸ h.2 ▸ summary c
    none
  primitive := structured? values

def cases_ (capacityFirst : Bool) (p : Checked) :
    Cases (Request.spec capacityFirst) Bool Unit (Payload Unit Unit) p where
  all := [false,true]
  covers := by intro s; cases s <;> decide
  classify := issued
  world _ := env
  pattern s := ⟨frame capacityFirst false,s,frame capacityFirst s,1⟩
  meaning s x := by
    unfold Request.spec
    rw [granted x]
    cases s <;> cases capacityFirst <;> rfl
  reader := reader p

abbrev Certificate (p : Checked) (q : CheckedProc) :=
  Selected (allocationReplies p q) (fun f => f.returned ∘ Request.spec true) p q

def certify? (p : Checked) (q : CheckedProc) : Option (Certificate p q) :=
  Selected.read? fun f => f.read? (cases_ true p) (fun _ _ => ⟨_,rfl⟩) q

end Init

end Vive.Core.Reference.Library.WordDeque
