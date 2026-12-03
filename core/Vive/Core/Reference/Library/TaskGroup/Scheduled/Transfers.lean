-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Credits

/-! Merge the per-lane transfers of guards, reservations and
    child handles. An ordinary return leaves only stopped
    lanes, with the total bounded by the requested count. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled

open Claim (Request)
open Dialogue (Method)
open Lane (Handles)
open Vive.Memory (Interleave)
variable {f : Method p dst} {id : Handles} {policy : RunPolicy} {pool : Nat}

abbrev Transfers (f : Method p dst) (id : Handles) (policy : RunPolicy) (pool : Nat) := Changes (Move f id policy pool)

theorem Changes.head (h : act need x give) (tail : Changes act give xs s) : Changes act need (x::xs) s :=
  .step (rest := []) (by simp) h (by simpa using tail)

private theorem end_ (skip : Skipped r w xs) :
    Transfers f id policy r.pool [] (stopped id r w xs) [.stopped] := by
  apply Changes.head (.acquire (r := r))
  apply Changes.head .read
  cases skip with
  | cancelled set_ => exact Changes.head (.cancel set_) (.nil (by simp))
  | empty no => exact Changes.head (.empty no) (.nil (by simp))
  | refused more => exact Changes.head (.refuse more) (Changes.head .denied (.nil (by simp)))

private theorem round_ {r : Request} (more : r.more) (task : Computed f policy r.item ok v) :
    Transfers f id policy r.pool [] (delivered id r ok v) [] := by
  apply Changes.head (.acquire (r := r))
  apply Changes.head .read
  apply Changes.head (.accept more)
  apply Changes.head .unlock
  cases ok
  · exact Changes.head .signal (Changes.head (.failure task) (.nil (by simp)))
  · exact Changes.head (.success task) (.nil (by simp))

theorem LaneLog.transfers (run : LaneLog f id policy pool log) : Transfers f id policy pool [] log [.stopped] := by
  induction run with
  | done _ skip => exact end_ skip
  | work _ more task _ ih => exact (round_ more task).append ih

private theorem pair : Transfers f id policy pool [] (retain id) [.pair] :=
  Changes.head .share (Changes.head .clone (.nil (by simp)))

private theorem release (xs : Ledger) : Transfers f id policy pool (.pair::xs) (retire id) xs :=
  .step (rest := xs) (by simp) .retire (.step (rest := xs) (by simp) .release (.nil (by simp)))

theorem Changes.frame (run : Changes act a log b) (added : Ledger) : Changes act (added ++ a) log (added ++ b) :=
  Changes.interleave (by simpa using Interleaving.CallTree.interleave_right .nil log) (.nil (by simp)) run

def resting (n : Nat) := List.replicate n Credit.stopped

theorem TeamLog.transfers (run : TeamLog f id policy pool count log) :
    ∃ n : Nat, 0 < n ∧ n ≤ max 1 count.toNat ∧ Transfers f id policy pool [] log (resting n) := by
  induction run with
  | single _ one => exact ⟨1,by decide,Nat.le_max_left ..,one.transfers⟩
  | denied _ one => exact ⟨1,by decide,Nat.le_max_left ..,(pair.append (release [])).append one.transfers⟩
  | forked many _ _ order ih ih' =>
    obtain ⟨i,hi,top,left⟩ := ih
    obtain ⟨j,hj,cap,right⟩ := ih'
    obtain ⟨lpos,_,rpos,_,sum⟩ := Workers.split_count many
    refine ⟨i+j,by omega,by omega,?_⟩
    have inner := (Changes.interleave order left right).frame [.pair]
    have run := (pair.append inner).append (release (resting i ++ resting j))
    simpa [resting] using run

end Vive.Core.Reference.Library.TaskGroup.Scheduled
