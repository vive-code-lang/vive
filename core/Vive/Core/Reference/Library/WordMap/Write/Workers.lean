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
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K] {s : Case} {q : Operation}

private def probe (q : Operation) : Lookup Mark State := ⟨.original,.mask,.atom .query,.atom .key,.hash,.pos,stored q⟩

private theorem resident (x : Sample s K) : (probe q).Describes (env q x) (s == .hit) K := by
  refine ⟨x.r.table,x.r.query,(x.r.contents q),x.r.invariant,Nat.le_max_left ..,rfl,x.found,?_⟩
  unfold QueryKey.result
  change _ = #[_,_,_,_,_,(x.r.table.get x.r.key).map _]
  by_cases hit : s = .hit
  · subst s; rw [x.resident];cases q <;> rfl
  · rw [show (s == .hit) = false by simp [hit],x.miss hit]; rfl

namespace Growth
variable {pack : Pack K}
private def bucketIn : Frame := #[reg .width,reg .needed]
private def bucketOut : Frame := #[reg .target,reg .needed]

private def buckets (h : s.grows) (c : Buckets.Certificate p proc) :
    Summary (env (K:=K) pack q (s := s)) p (entry (env pack q) proc bucketIn) 0 :=
  ⟨s.moves,bucketOut,0,⟨Buckets.cost,0⟩,false,fun x => by
    have found := c.selects (policy := x.r.policy) (m := x.r.mem) x.r.valid.layout x.r.need_fit
    rw [←x.choice h]
    simp only [Cost.bound,Nat.zero_mul,Nat.add_zero]
    exact found,by intro h; contradiction⟩

private def before : Frame := #[store .original,reg .mask,reg .target]
private def resized : Frame := #[store .resized,reg .newMask,reg .target]

private def rehash (move : s.moves) (c : Rehash.Certificate p proc K) :
    Summary (env (K:=K) pack q (s := s)) p (entry (env pack q) proc before) 0 :=
  ⟨s.ok,resized,1,⟨10,1⟩,false,fun x => by
    obtain ⟨layout,fit,eq,work⟩ := x.resizing move
    have done := c.rehashes (fields := pack (x.r.contents q)) (policy := x.r.policy) (m := x.r.mem) x.r.valid layout fit
    dsimp only at done
    rw [←eq,x.ok] at done
    exact done.extend (show Rehash.cost x.r.table x.r.target ≤ 10+1*x.r.units by unfold Rehash.cost; omega),
    by intro h; contradiction⟩

private def gapIn : Frame := #[store .resized,reg .newMask,reg .hash,.vacant]
private def gapOut : Frame := #[store .resized,reg .newMask,reg .hash,reg .dest]

private def gap (move : s = .grown) (c : Gap.Certificate p proc K) :
    Summary (env (K:=K) pack q (s := s)) p (entry (env pack q) proc gapIn) 1 :=
  ⟨true,gapOut,1,⟨6,4⟩,false,fun x => by
    have absent : x.r.next.get x.r.key = none := by
      rw [Request.next,x.r.prepared.2.2]
      exact x.miss (by rw [move]; decide)
    have call := c.locates (fields := pack (x.r.contents q)) (policy := x.r.policy) (m := x.r.allocation.mem) x.r.prepared.1 absent
    exact call.extend (show 6+4*x.r.next.depth x.r.key ≤ 6+4*x.r.units by dsimp only [Request.units]; omega),
    by intro h; contradiction⟩

def worker? [Home.Select K] [DecidableEq Instr] (pack : Pack K) (p : Checked) (q : Operation) (s : Case) : Summarize (env (K:=K) pack q (s := s)) p := fun proc f m => do
  if fresh : m = 0 then
    if grows : s.grows then
      if same : f = bucketIn then return fresh ▸ same ▸ buckets grows (← Buckets.certify? p proc)
    if move : s.moves then
      if same : f = before then return fresh ▸ same ▸ rehash move (← Rehash.certify? p proc)
  if live : m = 1 then
    if grown : s = .grown then
      if same : f = gapIn then return live ▸ same ▸ gap grown (← Gap.certify? p proc)
  none

end Growth

def worker? [Home.Select K] [QueryKey.Reader K] [DecidableEq Instr] (p : Checked) (q : Operation) (s : Case) : Summarize (env (K:=K) q (s := s)) p := fun proc f m =>
  Growth.worker? binding p q s proc f m <|> (probe q).worker? p resident proc f m

end Write

end Vive.Core.Reference.Library.WordMap
