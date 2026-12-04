-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import ViveProofs.Renderer.Views.Copy.Addresses
import Vive.C.Views.Copy.Model

/-! Successful execution of a parsed disjoint transfer establishes
    both backing and separation. Its result agrees on every live
    array cell with the memcpy segments of the supplied header. -/
namespace ViveProofs.Renderer.Views.ByteCopy
open Vive C.Views C.Views.Copy
open Renderer.Copying.Allocations (Mirror)
variable {j : Job} {d : Descriptor} {m : Heap} {p : Plan} {w : Worker} {f out : Frame}

private def Cell (d : Descriptor) (m : Heap) (i : UInt64) := ∃ loc, d.at? i = some loc ∧ loc.live m

private theorem validRead (read : d.load? m i = some b) : Cell d m i := by
  obtain ⟨loc,place,r⟩ := Option.bind_eq_some.mp read
  unfold Location.load? at r
  split at r
  · exact ⟨loc,place,by assumption⟩
  · contradiction

private theorem validWrite (write : d.store? m i b = some heap) : Cell d m i := by
  obtain ⟨loc,place,r⟩ := Option.bind_eq_some.mp write
  unfold Location.store? at r
  split at r
  · exact ⟨loc,place,by assumption⟩
  · contradiction

private theorem previous {src : Descriptor} (write : d.store? m i b = some heap) (seen : Cell src heap offset) : Cell src m offset := by
  obtain ⟨loc,ptr,live⟩ := seen
  exact ⟨loc,ptr,(live_iff write loc).mp live⟩

private theorem visited (path : Sequence j i k m after) (lo : i ≤ offset) (hi : offset < i+k) :
    Cell j.input m offset.toUInt64 ∧ Cell j.output m offset.toUInt64 := by
  induction path with
  | done => omega
  | @next h v m' x k out load store more ih =>
    by_cases eq : x = offset
    · subst offset; exact ⟨validRead load,validWrite store⟩
    · obtain ⟨a,b⟩ := ih (by omega) (by omega)
      exact ⟨previous store a,previous store b⟩

theorem backing (path : Sequence j 0 j.count.toNat m heap) : Holds j m := by
  have seen (k : UInt64) (inside : k.toNat < j.count.toNat) : Cell j.input m k ∧ Cell j.output m k := by
    simpa using visited path (Nat.zero_le k.toNat) (by simpa using inside)
  exact ⟨fun k h => (seen k h).1,fun k h => (seen k h).2⟩

theorem copied (bytes : j.copy m = some payload) (separate : j.disjoint) (code : C.Copying.Checked header) (initial : Mirror bases m flat) :
    ∃ updated, (C.Copying.read header).map (·.bytes (2^64-1) j.count.toNat (j.input.address bases).toNat (j.output.address bases).toNat flat) =
      some updated ∧ Mirror bases payload.heap updated := by
  have apart : Apart j := by intro a b x y; simpa only [Job.disjoint,x,y] using separate
  obtain ⟨state,updated,copy,library,mirror⟩ := linked code initial (backing (Job.transferred bytes)) apart
  cases Option.some.inj (bytes.symm.trans copy)
  exact ⟨updated,library,mirror⟩

theorem native (ran : p.perform j w f = some out) (code : C.Copying.Checked header) (initial : Mirror bases f.heap flat) :
    ∃ updated, (C.Copying.read header).map (·.bytes (2^64-1) j.count.toNat (j.input.address bases).toNat (j.output.address bases).toNat flat) =
      some updated ∧ Mirror bases out.heap updated := by
  obtain ⟨_,ok,more⟩ := Option.bind_eq_some.mp ran
  obtain ⟨result,bytes,rest⟩ := Option.bind_eq_some.mp more
  obtain ⟨slots,_,eq⟩ := Option.bind_eq_some.mp rest
  cases Option.some.inj eq
  have separate : j.disjoint := by unfold guard at ok; split at ok <;> first | assumption | contradiction
  exact copied bytes separate code initial

end ViveProofs.Renderer.Views.ByteCopy
