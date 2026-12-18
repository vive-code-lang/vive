-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.BankWrites.Conflicts
import Vive.Core.Requirements.Graph

/-! A repeated view argument may share its auxiliary bank if
    every forwarded position preserves it. On a generic caller,
    unresolved method choices produce residual requirements. -/
namespace ViveProofs.Packages.BankWrites
open Vive.Core BankEffects Vive.Analysis.Reachable

abbrev Hold := Formal → Bool

inductive Inspected (p : Checked) (ps : Procedures) (root : Formal) (hold : Hold) : Formal → Prop where
  | root : Inspected p ps root hold root
  | call (here : Inspected p ps root hold k) (active : hold k = false) (at_ : Resolved p ps k impl q)
      (step : Passes q k.2 impl j) : Inspected p ps root hold j

/-- Each active position resolves, preserves its bank locally, and
    forwards that bank only to positions covered by the inventory. -/
def Protects (p : Checked) (ps : Procedures) (hold : Hold) (xs : List Formal) :=
  ∀ k ∈ xs, hold k = false → ∃ impl q, Resolved p ps k impl q ∧ ∀ j, Passes q k.2 impl j → j ∈ xs

private def calls (p : Checked) (ps : Procedures) (hold : Hold) (k : Formal) :=
  if hold k then .ok [] else forwarding p.methods (index ps) k

private theorem follows : Reach [root] (calls p ps hold) k ↔ Inspected p ps root hold k := by
  constructor
  · intro h
    induction h with
    | root m => rw [List.mem_singleton.mp m]; exact .root
    | @step k xs j _ edge m ih =>
      cases e : hold k <;> simp [calls,e] at edge
      · obtain ⟨_,_,a,edges⟩ := resolved (p := p) (route_iff.mp edge)
        exact .call ih e a ((edges _).mp m)
      · cases edge; cases m
  · intro h
    induction h with
    | root => exact .root (by simp)
    | call _ a r edge ih =>
      obtain ⟨xs,has,paths⟩ := resolve r
      exact .step ih (by simpa [calls,a] using route_iff.mpr has) ((paths _).mpr edge)

private theorem closure : (∀ k ∈ xs, ∃ ys, calls p ps hold k = .ok ys ∧ ∀ j ∈ ys, j ∈ xs) ↔
    Protects p ps hold xs := by
  constructor
  · intro ok k m a
    obtain ⟨ys,e,steps⟩ := ok k m
    simp only [calls,a,Bool.false_eq_true,if_false] at e
    obtain ⟨impl,q,r,paths⟩ := resolved (p := p) (route_iff.mp e)
    exact ⟨impl,q,r,fun j x => steps j ((paths _).mpr x)⟩
  · intro ok k m
    cases e : hold k
    · obtain ⟨_,_,r,more⟩ := ok k m e
      obtain ⟨xs,has,paths⟩ := resolve r
      exact ⟨xs,by simpa [calls,e] using route_iff.mpr has,fun j x => more _ ((paths _).mp x)⟩
    · exact ⟨[],by simp [calls,e],by simp⟩

theorem shared_exact (ok : shared p.methods (index ps) root hold = .ok xs) :
    xs.Nodup ∧ Protects p ps hold xs ∧ ∀ k, k ∈ xs ↔ Inspected p ps root hold k := by
  obtain ⟨unique,paths,checked⟩ := reachableFromRoots_exact ok
  exact ⟨unique,closure.mp checked,fun _ => (paths _).trans follows⟩

theorem shares_iff : (∃ xs, shared p.methods (index ps) root hold = .ok xs) ↔
    ∃ xs, root ∈ xs ∧ Protects p ps hold xs := by
  change (∃ xs, reachableFromRoots [root] (calls p ps hold) = .ok xs) ↔ _
  simp only [admits_iff_finite_solution,closure,List.mem_singleton,forall_eq]

open Requirements

def pending (ctx : Context) (caller : String) : Hold :=
  if ctx.isConcrete caller then fun _ => false else conditional ctx.program.methods ctx.banks.get

def obligation (k : Formal) := Predicate.sharedBank ⟨k.1.name,k.1.types⟩ k.2

def residual (caller : String) (u : Use) (k : Formal) := Fact.mk caller {u with goal := obligation k}

private theorem reduced (u : Use) (g : u.goal = obligation k) (ctx : Context) :
    reduce ctx caller u = .ok out ↔ ∃ xs, shared ctx.program.methods ctx.banks.get k (pending ctx caller) = .ok xs ∧
      (xs.filterMap fun j => if pending ctx caller j then some (residual caller u j) else none) = out := by
  obtain ⟨⟨n,ts⟩,i⟩ := k
  unfold reduce
  rw [g]
  let build := fun (xs : List Formal) => xs.filterMap fun j => if pending ctx caller j then some (residual caller u j) else none
  let run := shared ctx.program.methods ctx.banks.get (⟨n,ts⟩,i) (pending ctx caller)
  change (run.mapError _ >>= fun xs => pure (build xs)) = .ok out ↔ ∃ xs, run = .ok xs ∧ build xs = out
  cases run <;> simp [Except.mapError,bind,Except.bind,pure,Except.pure]

theorem reduce_iff {ctx : Context} (idx : ctx.banks.get = index ctx.procs) (g : u.goal = obligation k) :
    (∃ out, reduce ctx caller u = .ok out) ↔
      ∃ xs, k ∈ xs ∧ Protects ctx.program ctx.procs (pending ctx caller) xs := by
  rw [←shares_iff,←idx]
  simp only [reduced u g]
  constructor
  · rintro ⟨_,xs,ran,_⟩
    exact ⟨xs,ran⟩
  · rintro ⟨xs,ran⟩
    exact ⟨_,xs,ran,rfl⟩

theorem residual_iff {ctx : Context} (idx : ctx.banks.get = index ctx.procs) (g : u.goal = obligation k)
    (ok : reduce ctx caller u = .ok out) : f ∈ out ↔
      ∃ j, Inspected ctx.program ctx.procs k (pending ctx caller) j ∧ pending ctx caller j ∧ f = residual caller u j := by
  obtain ⟨xs,hit,rfl⟩ := (reduced u g ctx).mp ok
  rw [idx] at hit
  obtain ⟨_,_,exact_⟩ := shared_exact hit
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨j,m,h⟩
    split at h
    · exact ⟨j,(exact_ _).mp m,by assumption,Option.some.inj h.symm⟩
    · contradiction
  · rintro ⟨j,m,yes,rfl⟩
    exact ⟨j,(exact_ _).mpr m,by simp [yes]⟩

private theorem unlocked {k : Formal} (open_ : ¬Conflict (outgoing p ps) k) :
    ∃ xs, outgoing p ps k = some xs := by
  cases h : outgoing p ps k
  · exact (open_ (.direct h)).elim
  · exact ⟨_,rfl⟩

/-- A generic obligation is fully discharged precisely when its
    finite forwarding graph contains no potential conflict. -/
theorem discharged {ctx : Context} (idx : ctx.banks.get = index ctx.procs) (g : u.goal = obligation k)
    (generic : ctx.isConcrete caller = false) :
    reduce ctx caller u = .ok [] ↔ Finite [k] (outgoing ctx.program ctx.procs) ∧ ¬MayWrite ctx.program ctx.procs k := by
  let p := ctx.program
  let ps := ctx.procs
  let hold := conditional p.methods (index ps)
  have hold_ : pending ctx caller = hold := by simp [pending,generic,hold,p,ps,idx]
  rw [reduced u g,idx,hold_,←conflict_iff]
  constructor
  · rintro ⟨xs,run,all⟩
    have active {j} (m : j ∈ xs) : hold j = false := by
      have a := List.filterMap_eq_nil_iff.mp all j m
      cases e : hold j <;> simp [e] at a ⊢
    obtain ⟨_,protect,exact_⟩ := shared_exact run
    have root_ := (exact_ k).mpr .root
    have yes (j) (m : j ∈ xs) : ∃ ys, outgoing p ps j = some ys ∧ ys ⊆ xs := by
      obtain ⟨impl,q,ok,step⟩ := protect j m (active m)
      obtain ⟨ys,call,paths⟩ := available (p := p) (procs := ps) ⟨active m,ok⟩
      exact ⟨ys,call,fun {_} h => step _ ((paths _).mp h)⟩
    have edge {j c} (m : j ∈ xs) (via : Forward (outgoing p ps) j c) : c ∈ xs := by
      obtain ⟨ys,call,step⟩ := yes j m
      exact step (by simpa [Forward,call] using via)
    have misses {j} (bad : Conflict (outgoing p ps) j) : j ∉ xs := by
      induction bad with
      | direct no => intro m; obtain ⟨_,ok,_⟩ := yes _ m; rw [no] at ok; contradiction
      | forwarded via _ ih => exact fun m => ih (edge m via)
    exact ⟨⟨xs,fun {_} m => (List.mem_singleton.mp m).symm ▸ root_,fun _ m _ => edge m⟩,fun h => misses h root_⟩
  · rintro ⟨⟨ys,root_,closed⟩,safe⟩
    classical
    let xs := ys.filter fun j => decide (¬Conflict (outgoing p ps) j)
    have mem (j) : j ∈ xs ↔ j ∈ ys ∧ ¬Conflict (outgoing p ps) j := by simp [xs]
    have active : ∀ j ∈ xs, hold j = false := by
      intro j m
      obtain ⟨_,hit⟩ := unlocked ((mem _).mp m).2
      exact (next_iff.mp hit).1
    have root : k ∈ xs := (mem k).mpr ⟨root_ (by simp),safe⟩
    have solutions : ∀ j ∈ xs, ∃ cs, calls p ps hold j = .ok cs ∧ cs ⊆ xs := by
      intro j h
      obtain ⟨m,no⟩ := (mem j).mp h
      obtain ⟨ys,hit⟩ := unlocked no
      have resolves := route_iff.mpr ((next_iff.mp hit).2)
      refine ⟨ys,by simpa [calls,active j h] using resolves,fun {c} e => ?_⟩
      have f : Forward (outgoing p ps) j c := by simpa [Forward,hit]
      exact (mem c).mpr ⟨closed _ m _ f,fun h => no (.forwarded f h)⟩
    obtain ⟨seen,ok⟩ := (admits_iff_finite_solution (roots := [k]) (callees := calls p ps hold)).mpr
      ⟨xs,by simpa using root,fun j h => let ⟨cs,r,t⟩ := solutions j h; ⟨cs,r,fun _ m => t m⟩⟩
    have subset (j) (re : Reach [k] (calls p ps hold) j) : j ∈ xs := by
      induction re with
      | root r => rwa [List.mem_singleton.mp r]
      | step _ r m ih =>
        obtain ⟨_,call,t⟩ := solutions _ ih
        cases Except.ok.inj (r.symm.trans call)
        exact t m
    refine ⟨seen,ok,List.filterMap_eq_nil_iff.mpr ?_⟩
    intro j m
    rw [active j (subset _ (((reachableFromRoots_exact ok).2.1 j).mp m))]
    rfl

/-- Absence from the package's exclusive positions means that the
    generic solver fully discharges every corresponding obligation. -/
theorem shareable {ctx : Context} (idx : ctx.banks.get = index ctx.procs)
    (generic : ctx.isConcrete caller = false) (u : Use)
    (ran : byteBankWrites ctx.program ctx.procs banked = .ok table) :
    i ∉ table.getD n [] ↔ ∀ k, Demanded ctx.program banked k → k.1.name = n → k.2 = i →
      reduce ctx caller {u with goal := obligation k} = .ok [] := by
  obtain ⟨xs,m,close⟩ := (admits _ _ _).mp ⟨_,ran⟩
  rw [position_iff ran]
  constructor
  · intro safe k d name slot
    refine (discharged idx rfl generic).mpr ⟨⟨xs,?_,close⟩,?_⟩
    · intro j root
      rw [List.mem_singleton.mp root]
      exact m (demand_iff.mpr d)
    · exact fun bad => safe ⟨_,d,name,slot,conflict_iff.mpr bad⟩
  · rintro ok ⟨k,d,x,y,bad⟩
    exact ((discharged idx rfl generic).mp (ok k d x y)).2 (conflict_iff.mp bad)

end ViveProofs.Packages.BankWrites
