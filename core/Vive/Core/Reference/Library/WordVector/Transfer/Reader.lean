-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Transfer.Primitives
import Vive.Core.Reference.Library.WordVector.Cursor.Move
import Vive.Core.Reference.Library.WordVector.Capacity.Reader

/-! Compose allocation, preflight and ordered transfer through selected
    provider calls and the public adapter’s result constructors. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Transfer
open Adapter

variable {q : Operation} {s : Label}

private def ask (v : State) : Frame := #[obj v,reg .len]
private def allocate (c : Capacity.Worker p proc .reserve) :
    Summary (env (q := .append) (s := s)) p (entry env proc (ask .target)) 0 :=
  ⟨s.acquired,ask .reserved,1,⟨c.cost.fixed,0⟩,false,fun x => by
    rw [←x.ok]
    have run := c.executes x.val.reserve
    simp only [Cost.bound,Nat.zero_mul,Nat.add_zero]
    exact run,by intro h; contradiction⟩

private def before : Frame := #[obj .cursor,obj .reserved,.vacant]
private def after : Frame := #[.vacant,obj .joined,obj .kept]
private def move (c : Cursor.Move.Certificate proc) (h : s.acquired) :
    Summary (env (q := q) (s := s)) p (entry env proc before) 1 :=
  ⟨true,after,1,⟨3,2⟩,false,fun x => by
    have spare := (x.val.available (x.ok.trans h)).2.2
    have run := c.move (p := p) (policy := x.val.policy) (m := x.val.acquire.mem) (h := 0) (src := x.val.kept) spare
    rw [Request.length,Nat.add_comm] at run
    exact run,by intro t; contradiction⟩

private def worker [DecidableEq Instr] (p : Checked) (q : Operation) (s : Label) :
    Summarize (env (q := q) (s := s)) p := fun proc f m => do
  if h : q = .append ∧ f = ask .target ∧ m = 0 then
    let c ← Capacity.worker? p proc .reserve
    return h.1 ▸ h.2.1 ▸ h.2.2 ▸ allocate c
  if h : f = before ∧ m = 1 ∧ s.acquired then
    let c ← Cursor.Move.certify? proc
    return h.1 ▸ h.2.1 ▸ move c.down h.2.2
  none

private def reader [DecidableEq Instr] (p : Checked) (q : Operation) (s : Label) :
    Reader (env (q := q) (s := s)) p where
  worker := worker p q s
  primitive := primitive q s
  compare op a b := match op,a,b with
    | .eq,.ref .len,.lit n =>
      if h : q = .append ∧ n = 0 then some ⟨!s.ready,fun x => by obtain ⟨rfl,rfl⟩ := h; exact empty x⟩ else none
    | .le,.ref .cut,.ref .len =>
      if h : q = .splitOff then some ⟨s.ready,fun x => by subst q; exact within x⟩ else none
    | _,_,_ => none
  calculate op a b := match op,a,b with
    | .sub,.ref .len,.ref .cut =>
      if h : s.ready then some ⟨.ref .count,fun x => count x h⟩ else none
    | _,_,_ => none

private def cases_ [DecidableEq Instr] (p : Checked) (q : Operation) :
    Cases (Request.spec (q := q)) Label Mark (Payload Mark State) p where
  all := [⟨false,false⟩,⟨false,true⟩,⟨true,false⟩,⟨true,true⟩]
  covers := by rintro ⟨_ | _,_ | _⟩ <;> decide
  classify := label
  world _ := env
  pattern := pattern q
  meaning := meaning q
  reader := reader p q

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Certificate p proc q) :=
  if h : q.signature proc then ((cases_ p q).certify? proc).map (Certificate.mk h) else none

end Transfer

end Vive.Core.Reference.Library.WordVector
