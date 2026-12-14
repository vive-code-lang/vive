-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Size.Cases
import Vive.Core.Reference.Library.WordMap.Buckets
import Vive.Core.Reference.Library.WordMap.Rehash.Kernel

/-! The symbolic calls in a resize request share the proved minimum
    layout selection and the complete staged transfer. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Size

open Adapter
variable {K : Type} [KeyForm K] [DecidableEq K] {q : Operation} {s : Status}

private def bucketArgs (q : Operation) (s : Status) : Frame := #[.word (base q),.word (need q s)]
private def bucketOut (q : Operation) (s : Status) : Frame := #[.word (.ref .target),.word (need q s)]

private theorem inputs (x : Sample q s K) :
    (env x).slots (bucketArgs q s) = Buckets.args x.val.base x.val.need := by
  change #[word ((env x).number (base q)),word ((env x).number (need q s))] = _
  rw [based,needed]; rfl

private theorem outputs (x : Sample q s K) :
    (env x).slots (bucketOut q s) = Buckets.output x.val.chosen x.val.need := by
  change #[word x.val.target.toUInt64,word ((env x).number (need q s))] = _
  rw [needed]; rfl

private def buckets (enabled : s.active) (w : Buckets.Certificate p proc) :
    Summary (env (K:=K) (q := q) (s := s)) p (entry env proc (bucketArgs q s)) 0 :=
  ⟨s.moves,bucketOut q s,0,⟨Buckets.cost,0⟩,false,fun x => by
    have on_ := (active x).symm.trans enabled
    have pick : s.moves = x.val.chosen.isSome := by rw [moves x,Request.moves,on_]; rfl
    simp only [Cost.bound,Nat.zero_mul,Nat.add_zero,entry,inputs,outputs,pick]
    exact w.selects x.val.base_layout (x.val.need_fit on_),by intro h; contradiction⟩

def state (updated : Bool) : Slot := .object (.atom updated)
def mark (updated : Bool) := if updated then Mark.resultMask else Mark.mask

private def rehashArgs (updated : Bool) : Frame :=
  #[state updated,.word (.ref (mark updated)),.word (.ref .target)]

private def resize (requested : s.moves) (w : Rehash.Certificate p proc K) :
    Summary (env (K:=K) (q := q) (s := s)) p (entry env proc (rehashArgs false)) 0 :=
  ⟨s.ok q,rehashArgs true,1,⟨10,1⟩,false,fun x => by
    have chosen := (moves x).symm.trans requested
    obtain ⟨_,layout,fit,eq⟩ := x.val.selected chosen
    have exe := w.rehashes (fields := binding x.val.read) (policy := x.val.policy) (m := x.val.mem) x.val.valid layout fit
    dsimp only at exe
    rw [←eq,←ok x] at exe
    have cost_ : (Cost.mk 10 1).bound (env x).units = Rehash.cost x.val.table x.val.target := by
      change 10+1*x.val.units = _
      simp [Request.units,chosen,Rehash.cost,Nat.add_comm]
    dsimp only
    rw [cost_]
    exact exe,by intro h; contradiction⟩

def worker? [Home.Select K] [DecidableEq Instr] (p : Checked) (q : Operation) (s : Status) :
    Summarize (env (K:=K) (q := q) (s := s)) p := fun proc f m => do
  if fresh : m = 0 then
    if choice : s.active then
      if a : f = bucketArgs q s then
        return fresh ▸ a ▸ buckets choice (← Buckets.certify? p proc)
    if move : s.moves then
      if a : f = rehashArgs false then
        return fresh ▸ a ▸ resize move (← Rehash.certify? p proc)
  none

end Size

end Vive.Core.Reference.Library.WordMap
