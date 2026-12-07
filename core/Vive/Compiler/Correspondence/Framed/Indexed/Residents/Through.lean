-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Residents.Attempt

/-! A prefix can reach any subscript of a resident path. All the
    earlier selectors successfully led to its current collection. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Residents
open Core Reference
open Frame.Order.Serial (Entry Visit Stack)

inductive Through (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (worker : Entry σ) (last : Sample σ) (leaf : Ty) (val : Reference.Value) :
    Visit σ → Ty → Reference.Value → Index → List Index → Prop where
  | current (seen : last.actual p policy oracle worker) :
      Through p policy oracle worker last leaf val last.visit leaf val last.input tail_
  | prior {s : Sample σ} (seen : s.actual p policy oracle worker) (before : Visit.Before p.graph policy oracle s.visit mid)
      (pick : Picks p.graph.records worker.proc.decl.layoutSite ty raw s.step child field)
      (tail_ : Through p policy oracle worker last leaf val mid child field i xs) :
      Through p policy oracle worker last leaf val s.visit ty raw s.input (i::xs)

variable {σ : Type} {p : Frame.Order.Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}
  {worker root : Entry σ} {v : Visit σ} {first x : Index} {last : Sample σ}

theorem Through.firstVisit (taken : Through p policy oracle worker last leaf val v ty raw first rest) :
    v.here p policy oracle worker first.value.ready := by
  cases taken with
  | current seen | prior seen => exact seen.1

theorem Through.split (taken : Through p policy oracle worker last leaf val v ty raw first rest) :
    ∃ (earlier : List (Sample σ)) (later : List Index), (earlier.head?.getD last).visit = v ∧
      earlier.map Sample.input ++ last.input::later = first::rest ∧
      Samples p policy oracle worker (earlier++[last]) ∧
      Selects p.graph.records worker.proc.decl.layoutSite ty raw (earlier.map Sample.step) leaf val := by
  induction taken with
  | current seen => exact ⟨[],_,rfl,rfl,Samples.one seen,.done⟩
  | prior seen before pick _ ih =>
    obtain ⟨xs,ys,who,order,all,selection⟩ := ih
    rw [←who] at before
    refine ⟨_::xs,ys,rfl,by simp [order],?_,.step pick selection⟩
    cases xs <;> exact all.add seen before

def ReachedAt (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ) (worker : Entry σ)
    (ks : List Machine.Continuation) (v : Visit σ) (ty : Ty) (src : Nat) (first : Index) (rest : List Index) (x : Index) :=
  ∃ old raw a, liveAt old.slots src = .ok raw ∧
    Through p policy oracle worker (a.sample x) a.ty (material a.raw) old ty (material raw) first rest ∧
    AtCell p policy oracle worker ks v x a

private theorem Cell.began (cell : Cell p worker.proc x stop src loan) (kind : element ty = some row)
    (typed : Typed p.graph policy oracle root) (saved : Stack p.graph policy oracle root worker ks)
    (now : v.here p policy oracle worker x.value.ready) :
    ReachedAt p policy oracle worker ks v ty src x rest x := by
  obtain ⟨a,attempt,rfl,rfl⟩ := cell.attempt kind typed saved now
  exact ⟨a.run.visit,a.raw,a,attempt.parent,.current attempt.actual,attempt⟩

private theorem Step.acquires (s : Step p q x k src row dst leaf) : ∃ stop loan, Cell p q x stop src loan := by
  cases s <;> exact ⟨_,_,by assumption⟩

theorem Route.index (loc : Route p worker.proc stop leaf cp ty src first rest) (wanted : x ∈ first::rest)
    (typed : Typed p.graph policy oracle root) (saved : Stack p.graph policy oracle root worker ks)
    (now : v.here p policy oracle worker x.value.ready) : ReachedAt p policy oracle worker ks v ty src first rest x := by
  have width : Width worker := now.active.actual.size.symm.trans (typed.current saved now.active).width
  induction loc with
  | last ty cell _ =>
    cases List.mem_singleton.mp wanted
    exact cell.began ty typed saved now
  | more ty step _ ih =>
    rcases List.mem_cons.mp wanted with same | hit
    · cases same
      obtain ⟨_,_,cell⟩ := step.acquires
      exact cell.began ty typed saved now
    · obtain ⟨mid,carrier,a,get,prefix_,visit⟩ := ih hit
      obtain ⟨old,n,raw,field,seen,before,parent,pick,value⟩ := step.previous ty width prefix_.firstVisit
      cases Except.ok.inj (get.symm.trans value)
      exact ⟨old,raw,a,parent,.prior seen before pick prefix_,visit⟩

end Vive.Compiler.Correspondence.Framed.Indexed.Residents
