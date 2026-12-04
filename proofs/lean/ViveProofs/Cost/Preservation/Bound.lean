-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Preservation.Trace
import ViveProofs.Cost.Preservation.Credits
import ViveProofs.Cost.Worklist

/-! The number of worklist pops, parent lookups, predicate tests and simultaneous pending entries in preservation planning. -/
namespace ViveProofs.Cost.Preservation

open Vive.Core CallFrame

/-- Parent records read by removals. Repeated occurrences in the
    actual reverse index are counted separately. -/
def notifications (back : Parents) : History → Nat
  | [] => 0
  | v::rest => (if v.removed then (back.getD (formal v.key) []).length else 0) + notifications back rest

def losses (hs : History) := (hs.filter (·.removed)).length

private theorem room {s} (h : Scheduled lookup work plan s) : s.1.length ≤ 2*work.length := by
  have le := Worklist.within (f:=fun _=>1) (ys:=claims work) h.queue.distinct
    (fun i m _ => claims_iff.mpr (h.pending i m))
  simpa only [Worklist.weight_one,claims,claims_length] using le

private theorem after (h : k ∈ (s : Plan)) : (s.erase k).size + 1 = s.size := by
  have present := Std.HashSet.isEmpty_eq_false_iff_exists_mem.mpr ⟨k,h⟩
  rw [Std.HashSet.isEmpty_eq_size_eq_zero,beq_eq_false_iff_ne] at present
  rw [Std.HashSet.size_erase,if_pos h]
  omega

structure Account (lookup : Bodies) (work : List Formal) (plan : Plan) (s : Queue) (history : History) (out : Plan) : Prop where
  pops : history.length ≤ s.1.length + 2*notifications (parents lookup work) history
  weighted : notifications (parents lookup work) history + credits out (links lookup work) = credits plan (links lookup work)
  losses : losses history + out.size = plan.size
  peak : ∀ t ∈ history, t.pending ≤ 2*work.length

theorem Run.account (r : Run lookup work plan q visits out) (ok : Scheduled lookup work plan q) :
    Account lookup work plan q visits out := by
  induction r with
  | finish _ => constructor <;> simp [notifications,losses]
  | @keep plan k todo hs dst queued valid _ ih =>
    obtain ⟨pops,weighted,lost,peak⟩ := ih (ok.keep valid)
    constructor
    · simp only [List.length_cons,notifications,Bool.false_eq_true,if_false,Nat.zero_add] at *
      omega
    · simpa only [notifications,Bool.false_eq_true,if_false,Nat.zero_add] using weighted
    · simpa [losses] using lost
    exact List.forall_mem_cons.mpr ⟨room ok,peak⟩
  | @drop plan k todo queued hs dst bad _ ih =>
    obtain ⟨pops,weighted,lost,peak⟩ := ih ok.drop
    have cost := (revisited ok.queue.pop k (parents lookup work)).2.2
    have charged := spent bad.1 (links lookup work)
    have removed := after bad.1
    constructor
    · simp only [List.length_cons,notifications,if_true,nextQueue] at *
      omega
    · simp only [notifications,if_true,parents_eq,List.length_reverse]
      omega
    · simp only [losses,List.filter_cons,if_true,List.length_cons] at *
      omega
    exact List.forall_mem_cons.mpr ⟨room ok,peak⟩

/-- The size parameters are distinct requested formals and forwarding
    occurrences. A failed key is erased exactly once. -/
structure Bound (lookup : Bodies) (work : List Formal) (visits : History) (out : Plan) : Prop where
  pops : visits.length ≤ 2*work.length + 4*(links lookup work).length
  inspected : visits.length + out.size ≤ 4*(work.length + (links lookup work).length)
  notifications : notifications (parents lookup work) visits ≤ 2*(links lookup work).length
  losses : losses visits + out.size = 2*work.length
  peak : ∀ t ∈ visits, t.pending ≤ 2*work.length

theorem result_bound (once : work.Nodup) (r : ResultOf lookup work visits out) : Bound lookup work visits out := by
  obtain ⟨pops,used,lost,peak⟩ := r.account (initial once)
  have sz : (Std.HashSet.ofList (claims work)).size = (claims work).length := Std.HashSet.size_ofList (by
    simpa only [beq_eq_false_iff_ne] using claims_nodup once)
  have entitled := credits_le (.ofList (claims work)) (links lookup work)
  rw [sz,claims_length] at lost
  change visits.length ≤ (claims work).length + _ at pops
  rw [claims_length] at pops
  exact ⟨by omega,by omega,by omega,lost,peak⟩

theorem bounded (run : discovery lookup needs = .ok work) :
    ∃ visits, ResultOf lookup work visits (inferFrom lookup needs) ∧ Bound lookup work visits (inferFrom lookup needs) := by
  obtain ⟨trace,ok⟩ := traced run
  exact ⟨trace,ok,result_bound (Vive.Analysis.Reachable.reachableFromRoots_exact run).1 ok⟩

end ViveProofs.Cost.Preservation
