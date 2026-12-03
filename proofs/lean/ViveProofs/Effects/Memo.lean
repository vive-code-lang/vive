-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Resolve
import ViveProofs.Effects.Forward

/-! Checking all forwarding declarations with a shared memo table. -/
namespace ViveProofs.Effects.Forward
open Vive.Surface Vive.Surface.Resolve
open Vive.Core.Result (bind_ok)

def Solved (policy : ForwardPolicy) (ds : Declarations) (st : ForwardState) (name : String) :=
  ∃ f, Resolves policy ds name f ∧ (Alias ds name → st.resolved[name]? = some f)

def Valid (policy : ForwardPolicy) (ds : Declarations) (names : Array String) (st : ForwardState) :=
  Records policy ds st ∧ ∀ n ∈ names, Solved policy ds st n

private theorem request_iff (ds st n out) :
    resolveRequest policy ds st n = .ok out ↔ ∃ fn, resolveForward policy ds n st = .ok (fn,out) := by
  unfold resolveRequest
  cases resolveForward policy ds n st with
  | error _ => simp [Functor.map,Except.map]
  | ok val =>
    obtain ⟨f,s⟩ := val
    simp [Functor.map,Except.map]

private theorem collected (good : Records policy ds first)
    (run : (names : List String).foldlM (resolveRequest policy ds) first = .ok out) :
    Records policy ds out ∧ Extends first out ∧ (∀ k ∈ out.resolved, k ∈ first.resolved ∨ Alias ds k) ∧
      ∀ n ∈ names, Solved policy ds out n := by
  induction names generalizing first with
  | nil =>
    cases Except.ok.inj run
    exact ⟨good,fun _ _ => id,fun _ m => .inl m,by simp⟩
  | cons n ns ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨st,done,run⟩ := bind_ok run
    obtain ⟨fn,lookup⟩ := (request_iff ..).mp done
    have cert := checked good lookup
    obtain ⟨valid,extended,written,mem⟩ := ih cert.records run
    refine ⟨valid,fun k f hit => extended k f (cert.extends_ k f hit),?_,?_⟩
    · intro key h
      exact (written key h).elim (cert.writes key) Or.inr
    intro k incl
    rcases List.mem_cons.mp incl with rfl | seen
    · exact ⟨fn,cert.valid,fun alias => extended _ fn (cert.stored alias)⟩
    · exact mem _ seen

theorem valid (done : collectForwards ds names policy = .ok out) : Valid policy ds names out := by
  unfold collectForwards at done
  rw [←Array.foldlM_toList] at done
  obtain ⟨out_,_,_,mem⟩ := collected initial done
  exact ⟨out_,fun n h => mem n (Array.mem_toList.mpr h)⟩

theorem stored_alias (done : collectForwards ds names policy = .ok out) (present : k ∈ out.resolved) : Alias ds k := by
  unfold collectForwards at done
  rw [←Array.foldlM_toList] at done
  rcases (collected initial done).2.2.1 k present with old | new_
  · simp at old
  · exact new_

private theorem finished (good : Records policy ds first) (idle : Idle first)
    (all_ : ∀ n ∈ (ns : List String), ∃ fn, Resolves policy ds n fn) :
    ∃ state, ns.foldlM (resolveRequest policy ds) first = .ok state := by
  induction ns generalizing first with
  | nil => exact ⟨_,rfl⟩
  | cons k ns ih =>
    obtain ⟨fn,res⟩ := all_ k List.mem_cons_self
    obtain ⟨next,done⟩ := idle.resolve good res
    have cert := checked good done
    obtain ⟨out,go⟩ := ih cert.records (cert.idle idle) (fun n h => all_ n (List.mem_cons_of_mem _ h))
    refine ⟨out,?_⟩
    have hit := (request_iff ..).mpr ⟨fn,done⟩
    rw [List.foldlM_cons,hit]
    exact go

/-- All requests succeed exactly when each member admits a finite valid
    declaration chain. The result is independent of request order. -/
theorem collect_iff :
    (∃ out, collectForwards ds names policy = .ok out) ↔ ∀ n ∈ names, ∃ fn, Resolves policy ds n fn := by
  constructor
  · rintro ⟨out,done⟩ n mem
    obtain ⟨fn,body,_⟩ := (valid done).2 _ mem
    exact ⟨fn,body⟩
  · intro h
    unfold collectForwards
    rw [←Array.foldlM_toList]
    exact finished initial (by simp [Idle]) (fun n mem => h n (Array.mem_toList.mp mem))

theorem memo (done : collectForwards ds names policy = .ok out) (req : n ∈ names) (alias : Alias ds n) :
    out.resolved[n]? = some fn ↔ Resolves policy ds n fn := by
  refine ⟨(valid done).1 n fn, fun res => ?_⟩
  obtain ⟨g,h,stored⟩ := (valid done).2 n req
  rw [←h.unique res]
  exact stored alias

theorem member (built : linkGraph g lib = .ok result) (names : (Resolve.Names.collect g).qualifiedTypes = true) :
    ∃ pre : Collected, ∃ state, g.modules.foldlM (collectUnit (Resolve.Names.collect g)) {} = .ok pre ∧
      collectForwards pre.all pre.forwards = .ok state ∧ result = materialize g.root state pre.linked := by
  unfold linkGraph at built
  obtain ⟨_,_,built⟩ := bind_ok built
  obtain ⟨⟨linked,all,fs⟩,collected,built⟩ := bind_ok built
  dsimp only at built
  rw [names] at built
  obtain ⟨_,_,built⟩ := bind_ok built
  obtain ⟨_,_,built⟩ := bind_ok built
  obtain ⟨state,done,built⟩ := bind_ok built
  exact ⟨_,state,collected,done,(Except.ok.inj built).symm⟩

end ViveProofs.Effects.Forward
