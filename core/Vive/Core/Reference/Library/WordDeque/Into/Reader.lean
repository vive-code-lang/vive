-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Into.Discard

/-! Validate consuming iterator construction and length through their
    packed representation, and apply the discard loop at release. -/
namespace Vive.Core.Reference.Library.WordDeque

namespace Into
open Adapter

private def input : Frame := #[.object initial]
private def summary (c : Discard.Certificate p proc) :
    Summary (env true (s := s)) p (entry (env true) proc input) 0 :=
  ⟨true,#[.vacant],1,⟨c.proof.rate,c.proof.rate⟩,false,fun x => by
    have run := c.disposes x.val
    rw [Nat.mul_succ,Nat.add_comm] at run; exact run,by intro h; contradiction⟩
private def metrics : Image.Metrics (values true (s := s)) false :=
  ⟨fun x => x.val.deq.image,.ref .len,.ref .cap,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

private def reader [DecidableEq Instr] (p : Checked) (q : Operation) (s : Bool) : Reader (env true (s := s)) p where
  worker proc f m := do
    if q != .discard then none
    if h : m = 0 ∧ f = input then
      let c ← Discard.certify? p proc
      return h.1 ▸ h.2 ▸ summary c
    none
  primitive op f m := metrics.effect? op f m <|> structured? (values true) op f m

private def cases_ [DecidableEq Instr] (p : Checked) (q : Operation) : Cases q.spec Bool Mark (Payload Mark Bool) p where
  all := [false,true]
  covers := by intro s; cases s <;> decide
  classify := live
  world _ := env true
  pattern _ := pattern q
  meaning _ _ := by cases q <;> rfl
  reader := reader p q

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Certificate p proc q) :=
  if h : shape q proc then ((cases_ p q).certify? proc).map (Certificate.mk h) else none

end Into

end Vive.Core.Reference.Library.WordDeque
