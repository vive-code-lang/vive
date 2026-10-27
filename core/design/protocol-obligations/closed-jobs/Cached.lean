import Reduced

namespace ClosedJobs
open Vive Concurrent

private structure Saved (R : Type) where
  entries : List (Place × List R)
  otherwise : Bags R

private def lookupSaved (fallback : Bags R) (p : Place) : List (Place × List R) → List R
  | [] => fallback p
  | (key,value) :: rest => if p = key then value else lookupSaved fallback p rest

private def Saved.read (s : Saved R) (p : Place) := lookupSaved s.otherwise p s.entries

/-- Construct the entries before returning the callable inventory. -/
@[noinline] private def capture (keys : List Place) (bags : Bags R) : Saved R :=
  ⟨keys.map (fun p => (p,bags p)),bags⟩

def snapshot (keys : List Place) (w : World R) : World R :=
  let saved := capture keys w.bags
  {w with bags := saved.read}

private theorem saved_lookup (keys : List Place) (bags : Bags R) (p : Place) :
    lookupSaved bags p (keys.map (fun k => (k,bags k))) = bags p := by
  induction keys with
  | nil => rfl
  | cons k keys ih => by_cases eq : p = k <;> simp [lookupSaved,eq,ih]

private theorem snapshot_eq (keys : List Place) (w : World R) : snapshot keys w = w := by
  have same : (capture keys w.bags).read = w.bags :=
    funext (fun p => saved_lookup keys w.bags p)
  cases w
  simp_all [snapshot]

def cachedSearch [DecidableEq R] (keys : List Place) (n : Nat) (r : R) : Nat → World R → Bool
  | 0, w => settled n r w
  | fuel+1, w =>
    let w := snapshot keys w
    settled n r w || (!(choices n w).isEmpty && (choices n w).all fun a =>
      match tick w (.run a) with
      | .error _ => false
      | .ok next => cachedSearch keys n r fuel next)

theorem cached_eq [DecidableEq R] (keys : List Place) (n fuel : Nat) (r : R) (w : World R) :
    cachedSearch keys n r fuel w = reduced n r fuel w := by
  induction fuel generalizing w with
  | zero => rfl
  | succ fuel ih =>
    simp only [cachedSearch,snapshot_eq,reduced]
    congr 3
    funext a
    cases step : tick w (.run a) <;> simp [ih]

/-- These are the places an effectful worker can actually inspect. Any place
    omitted from the cache still uses the original scheduler inventory. -/
def usedPlaces (jobs : Transfer.Jobs 1) : List Place :=
  .cleanup :: .finished :: ((List.range jobs.length).flatMap (fun a =>
    let ops := jobs[a]?.getD []
    if ops.isEmpty then [] else .task a :: ops.filterMap (fun op => match op with
      | .send q _ | .receive q _ => some (.mailbox q)
      | .release _ => none))).eraseDups

def checkCached (jobs : Transfer.Jobs 1) := Transfer.checkJobs jobs &&
  cachedSearch (usedPlaces jobs) jobs.length 0 (jobBudget jobs) (Transfer.workers [0] jobs)

theorem cached_decision (jobs : Transfer.Jobs 1) (id : Nat) : checkCached jobs = closedAt id jobs := by
  rw [← decision jobs id]
  simp [checkCached,check,cached_eq]

end ClosedJobs

#print axioms ClosedJobs.cached_decision
