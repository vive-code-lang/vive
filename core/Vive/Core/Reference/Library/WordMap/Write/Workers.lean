-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Write.Case
import Vive.Core.Reference.Library.WordMap.Lookup
import Vive.Core.Reference.Library.WordMap.Buckets
import Vive.Core.Reference.Library.WordMap.Gap
import Vive.Core.Reference.Library.WordMap.Rehash.Kernel

/-! Each internal call on the write path has its own checked loop summary.
    The source and target probe widths can differ after a resize. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Write

open Adapter
variable {s : Case}

private def probeIn : Frame := #[store .original,reg .mask,reg .key,.vacant,.vacant]
private def probeOut : Frame := #[store .original,reg .mask,reg .key,reg .hash,reg .pos]

private def probe (c : Lookup.Certificate p proc .probe) :
    Summary (env (s := s)) p (entry env proc probeIn) 0 :=
  ⟨s == .hit,probeOut,0,c.cost,false,fun x => by
    rw [←x.found]
    exact (c.probes x.r.table x.r.valid x.r.key x.r.policy x.r.mem).extend
      (c.cost.mono (show x.r.table.depth x.r.key ≤ x.r.units from Nat.le_max_left ..)),by intro h; contradiction⟩

private def bucketIn : Frame := #[reg .width,reg .needed]
private def bucketOut : Frame := #[reg .target,reg .needed]

private def buckets (h : s.grows) (c : Buckets.Certificate p proc) :
    Summary (env (s := s)) p (entry env proc bucketIn) 0 :=
  ⟨s.moves,bucketOut,0,⟨Buckets.cost,0⟩,false,fun x => by
    have found := c.selects (policy := x.r.policy) (m := x.r.mem) x.r.valid.layout x.r.need_fit
    rw [←x.choice h]
    simp only [Cost.bound,Nat.zero_mul,Nat.add_zero]
    exact found,by intro h; contradiction⟩

private def before : Frame := #[store .original,reg .mask,reg .target]
private def resized : Frame := #[store .resized,reg .newMask,reg .target]

private def rehash (move : s.moves) (c : Rehash.Certificate p proc) :
    Summary (env (s := s)) p (entry env proc before) 0 :=
  ⟨s.ok,resized,1,⟨10,1⟩,false,fun x => by
    obtain ⟨layout,fit,eq,work⟩ := x.resizing move
    have done := c.rehashes (policy := x.r.policy) (m := x.r.mem) x.r.valid layout fit
    dsimp only at done
    rw [←eq,x.ok] at done
    exact done.extend (show Rehash.cost x.r.table x.r.target ≤ 10+1*x.r.units by unfold Rehash.cost; omega),
    by intro h; contradiction⟩

private def gapIn : Frame := #[store .resized,reg .newMask,reg .hash,.vacant]
private def gapOut : Frame := #[store .resized,reg .newMask,reg .hash,reg .dest]

private def gap (move : s = .grown) (c : Gap.Certificate p proc) :
    Summary (env (s := s)) p (entry env proc gapIn) 1 :=
  ⟨true,gapOut,1,⟨7,4⟩,false,fun x => by
    have absent : x.r.next.get x.r.key = none := by
      rw [Request.next,x.r.prepared.2.2]
      exact x.miss (by rw [move]; decide)
    have call := c.locates (policy := x.r.policy) (m := x.r.allocation.mem) x.r.prepared.1 absent
    exact call.extend (show 7+4*x.r.next.depth x.r.key ≤ 7+4*x.r.units by dsimp only [Request.units]; omega),
    by intro h; contradiction⟩

def worker? [DecidableEq Instr] (p : Checked) (s : Case) : Summarize (env (s := s)) p := fun proc f m => do
  if fresh : m = 0 then
    if same : f = probeIn then return fresh ▸ same ▸ probe (← Lookup.certify? p proc .probe)
    if grows : s.grows then
      if same : f = bucketIn then return fresh ▸ same ▸ buckets grows (← Buckets.certify? p proc)
    if move : s.moves then
      if same : f = before then return fresh ▸ same ▸ rehash move (← Rehash.certify? p proc)
  if live : m = 1 then
    if grown : s = .grown then
      if same : f = gapIn then return live ▸ same ▸ gap grown (← Gap.certify? p proc)
  none

end Write

end Vive.Core.Reference.Library.WordMap
