-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Flow
import Vive.C.Sync.Lock.Parser

/-! Verify all emitted branches and both retry backedges. The state at a refused blocking lock or close must reproduce the entire corresponding C cursor, including saved private frames. The two equalities let the finite proof cover arbitrary numbers of lock and close retries. -/
namespace Vive.C.Sync.Lock

open Callback.Workers (Term Program symbolic)
open Native (cost)
variable {p : Program} {sym : String} {c : Config} {tag : Bool}

def route (p : Program) (sym : String) (c : Config) (tag : Bool) (xs : List (Event Term)) :=
  (start p (cost p) sym (symbolic (test c tag)) modes (args param)).bind (posts p (test c tag) · xs)

theorem route_append (a b : List (Event Term)) :
    route p sym c tag (a++b) = (route p sym c tag a).bind (posts p (test c tag) · b) := by
  unfold route
  cases start p (cost p) sym (symbolic (test c tag)) modes (args param) <;> simp [posts,List.foldlM_append]

def Returns (p : Program) (sym : String) (c : Config) (tag : Bool) (kind : PathKind) :=
  route p sym c tag (specification c tag kind) = some (.ret (expected c tag kind))
instance : Decidable (Returns p sym c tag k) := by unfold Returns; infer_instance

def Repeat (p : Program) (sym : String) (c : Config) (tag : Bool) (before : List (Event Term)) (event : Event Term) :=
  route p sym c tag (before++[event]) = route p sym c tag before
instance : Decidable (Repeat p sym c tag xs evt) := by unfold Repeat; infer_instance

theorem Repeat.absorb (h : Repeat p sym c tag pre evt) (n : Nat) (end_ : List (Event Term)) :
    route p sym c tag (pre ++ List.replicate n evt ++ end_) = route p sym c tag (pre++end_) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show pre ++ List.replicate (n+1) evt ++ end_ = (pre ++ [evt]) ++ (List.replicate n evt ++ end_) by
      simp [List.replicate_succ,List.append_assoc]]
    rw [route_append,h,←route_append,←List.append_assoc,ih]

def Retries (p : Program) (sym : String) (c : Config) (tag second : Bool) :=
  let v := symbol c tag
  Repeat p sym c tag (v.creation ++ v.edits second) v.stale ∧ Returns p sym c tag (.worked 0 second 0)
instance : Decidable (Retries p sym c tag second) := by unfold Retries; infer_instance

def Plan (p : Program) (sym : String) (c : Config) :=
  ∀ tag : Bool, Returns p sym c tag .exhausted ∧ Returns p sym c tag .refused ∧
    Repeat p sym c tag (symbol c tag).creation ((symbol c tag).busy (symbol c tag).one) ∧ ∀ second, Retries p sym c tag second

instance : Decidable (Plan p sym c) := by unfold Plan; infer_instance

theorem Plan.validate (plan : Plan p sym c) (tag : Bool) (k : PathKind) : Returns p sym c tag k := by
  obtain ⟨pay,host,lock,close⟩ := plan tag
  cases k with
  | exhausted => exact pay
  | refused => exact host
  | worked m second n =>
    obtain ⟨last,out⟩ := close second
    unfold Returns specification Values.events
    let v := symbol c tag
    change route p sym c tag (v.creation ++ List.replicate m (v.busy v.one) ++ v.edits second ++ List.replicate n v.stale ++ v.retirement second) = _
    rw [List.append_assoc _ _ (v.retirement second),List.append_assoc _ (v.edits second),lock.absorb]
    rw [←List.append_assoc,←List.append_assoc,last.absorb]
    simpa [Returns,specification,Values.events,expected,Values.answer] using out

theorem Plan.executes (plan : Plan p sym c) (n : UInt64) (ids : Keys) (k : PathKind)
    (trace : Issued header text service 0 h ((values c n ids).events k) after_ es)
    (fuel : ((values c n ids).events k).length ≤ budget) :
    execute p sym header text modes (args n) service h budget =
      some ⟨returned n ((values c n ids).answer k),(values c n ids).events k,after_,es⟩ := by
  let tag := c.compare n
  let e := env n ids
  let xs := specification c tag k
  have path : Path p sym (test c tag) modes (args param) xs (expected c tag k) := plan.validate tag k
  have timed := journal c n ids k
  rw [←timed] at trace fuel
  have ok := path.executes (valid n ids c) trace (n := budget) (by simpa [log] using fuel)
  rw [computation,timed] at ok
  exact ok

end Vive.C.Sync.Lock
