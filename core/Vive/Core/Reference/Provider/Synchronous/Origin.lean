-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Synchronous.Replay
import Vive.Core.Reference.Provider.Prefix
import Vive.Core.Reference.Provider.Caller

/-! Locate the issuing frame and the full suspended stack
    of a callback fault. Ordinary calls preserve its
    diagnostic while unwinding successive outer frames. -/
namespace Vive.Core.Reference.Provider.Synchronous

open Machine
open Replay (Request)
open ParallelReturn (unwind)
variable {s : Service σ}

def Origin (s : Service σ) (p : Checked) (policy : RunPolicy) (q : CheckedProc) (args : Slots)
    (initial : Memory) (h : σ) (stop : Stop) (mem : Memory) (k : σ) :=
  ∃ f stack before host, Prefix p policy s.ordinary.oracle q args initial h f stack before host ∧
    ∃ (r : Request p f), ∃ why m, stop = .fault why ∧ s r.callee.decl r.values before host = .ok (.fault why,m,k) ∧
      mem = disposed r stack m

private theorem origin (r : Raised s p policy f stack before host stop mem k)
    (prefix_ : Prefix p policy s.ordinary.oracle q args init h f stack before host) :
    Origin s p policy q args init h stop mem k := by
  induction r with
  | here req sent => exact ⟨_,_,_,_,prefix_,req,_,_,rfl,sent,rfl⟩
  | before step _ ih => exact ih (.next prefix_ step)

private theorem extends_ (pref : Prefix p policy s.ordinary.oracle q args init h f stack before host)
    (r : Raised s p policy f stack before host stop mem k) :
    Raised s p policy (frame q args) [] init h stop mem k := by
  induction pref with
  | begin => exact r
  | next _ step ih => exact ih (.before step r)

theorem Raised.iff_origin :
    Raised s p policy (frame q args) [] init h stop mem k ↔ Origin s p policy q args init h stop mem k := by
  constructor
  · exact fun r => origin r .begin
  · rintro ⟨_,_,_,_,pref,req,_,_,rfl,sent,rfl⟩
    exact extends_ pref (.here req sent)

theorem disposed_append (r : Request p f) (more : List Continuation) :
    disposed r (stack ++ more) m = unwind more (disposed r stack m) := by
  simp [disposed,unwind,Destruction.unwindValues,List.flatMap_append,List.foldl_append]

theorem Raised.under (r : Raised s p policy f stack m h stop mem k) (saved : Continuation) (tail : List Continuation) :
    Raised s p policy f (stack ++ saved :: tail) m h stop (unwind (saved::tail) mem) k := by
  induction r with
  | here req sent => rw [←disposed_append]; exact .here req sent
  | before step _ ih => exact .before (step.under saved tail) ih

end Vive.Core.Reference.Provider.Synchronous
