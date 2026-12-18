-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Materialization.Instructions
import ViveProofs.Diagnostics.Clone.Stream

/-! Every selected instance reconstructs a declaration from its reachable rows, including its native callback and a snapshot for an in-place hash. -/
namespace ViveProofs.Cost.Materialization

open Vive.Core KeyLower

open Packages.Instances
open Diagnostics.Clone (Emit written)

private theorem writes (ops : List Vive.Source.Instruction) (a : Array Line) (line : Line) :
    ∃ b, (forIn ops a fun x out => (pure (ForInStep.yield (out.push (written leaves bs line x))) : Result _)) = .ok b := by
  induction ops generalizing a with
  | nil => exact ⟨_,rfl⟩
  | cons x xs ih => rw [List.forIn_cons,pure_bind];exact ih _

private theorem bind_total {f : α → Result β} (src : ∃ x, u = .ok x) (all : ∀ x, ∃ y, f x = .ok y) :
    ∃ y, (u >>= f) = .ok y := by
  obtain ⟨_,rfl⟩ := src
  exact all _

theorem body {emit : Emit}
    (each : ∀ ins pc, (ins,pc) ∈ rows → ∀ locals rest, ∃ z, emit locals d.body[pc]! ins rest = .ok z) :
    ∃ r, clone.visit d bs emit leaves rows locals labels initial = .ok r := by
  induction rows generalizing locals labels initial with
  | nil => exact ⟨_,rfl⟩
  | cons x xs ih =>
    obtain ⟨ins,pc⟩ := x
    obtain ⟨⟨code,more⟩,hit⟩ := each _ _ List.mem_cons_self locals xs
    rw [clone.visit,hit]
    have step := fun ins pc h=>each ins pc (List.mem_cons_of_mem _ h)
    cases more <;> simp only [bind,Except.bind,pure,Except.pure]
    all_goals apply bind_total (writes code _ _)
    all_goals exact fun _ => ih step

private theorem rows {p : Checked} (run : p.instancesFrom seeds = .ok all) (m : i ∈ all) (hit : p.findProc? i.name = some q) :
    ∃ rows, q.reachable = .ok rows := by
  obtain ⟨_,read,bounds⟩ := ((covers run).resolved _ m).1
  cases Option.some.inj (read.symm.trans hit)
  have ok := (CheckedProc.callSites_ok_iff _).mpr bounds
  unfold CheckedProc.reachable CheckedProc.filterMapReachable
  unfold CheckedProc.callSites at ok
  cases h : q.bodyFlow
  · rw [h] at ok; contradiction
  exact ⟨_,rfl⟩

theorem copy (ok : check raw = .ok p) (run : p.instancesFrom seeds = .ok all) (names : Symbols all named) (m : i ∈ all) :
    ∃ d, clone (.build p named key) at_ i name = .ok d := by
  obtain ⟨q,read,_⟩ := ((covers run).resolved _ m).1
  simp only [clone,procedure_iff.mpr read,bind,Except.bind]
  by_cases native : q.decl.nativeLeaf.isSome
  · simp only [native,if_true]
    cases cb : q.decl.callback
    · exact ⟨_,rfl⟩
    rename_i h
    obtain ⟨n,ts⟩ := h
    have leaf : ¬q.LocalBody := by simp [CheckedProc.LocalBody,Option.isSome_iff_ne_none.mp native]
    obtain ⟨t,s,hit,lookup⟩ := call run names m read (.inr ⟨leaf,cb⟩)
    simp only [Option.mapM,hit,InstanceNames.lookup_build,lookup,bind,Except.bind,pure,Except.pure]
    exact ⟨_,rfl⟩
  simp only [if_neg native,pure,Except.pure]
  cases q.decl.byteMap <;> try exact ⟨_,rfl⟩
  obtain ⟨selected,found⟩ := rows run m read
  rw [found]
  let bs := q.decl.params.zip i.types
  let emit := reifyInstruction (.build p named key) (ValueInputs.bodyScope q.decl) bs
  let locals := q.decl.locals.map (fun s=>{s with ty := s.ty.subst bs})
  obtain ⟨⟨_,_,_⟩,made⟩ : ∃ out, clone.visit q.decl bs emit (privateLeaves p.procedure named) selected locals [] #[] = .ok out :=
    body (fun _ _ use _ _ => reifies (inputs ok run names m read found use))
  simp only [emit,locals,bs] at made
  simp only [made]
  exact ⟨_,rfl⟩

private theorem symbol {xs : List (ProcInstance × String)} (hit : i ∈ xs.map Prod.fst) : ∃ s, xs.lookup i = some s := by
  induction xs with
  | nil => cases hit
  | cons pair xs ih =>
    obtain ⟨j,n⟩ := pair
    by_cases same : i=j
    · subst i;exact ⟨n,by simp⟩
    obtain ⟨s,ok⟩ := ih ((List.mem_cons.mp hit).resolve_left same)
    exact ⟨s,by simp [List.lookup,beq_eq_false_iff_ne.mpr same,ok]⟩

theorem copies {named : List (ProcInstance × String)} (ok : check raw = .ok p) (run : p.instancesFrom seeds = .ok all) (keys : named.map Prod.fst = all) :
    ∃ ps, named.mapM (fun (i,s) => clone (.build p named key) name i s) = .ok ps := by
  have names : Symbols all named := fun _ h=>symbol (by rwa [keys])
  apply Packages.mapM_exists.mpr
  rintro ⟨i,sym⟩ m
  exact copy ok run names (by rw [←keys];exact List.mem_map_of_mem m)

end ViveProofs.Cost.Materialization
