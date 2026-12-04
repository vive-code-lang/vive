-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.TableClaims

/-! A suffix fact originates in an instruction initializing a table.
    Agreement on the resulting preservation demands identifies both
    principal assignments, including unreachable code and loops. -/
namespace ViveProofs.Typing.Producer.Tables
open Vive.Core Vive.Core.Typing Vive.Analysis
open VacantSuffix (Fact)

def Seeded (code : Array Instr) (f : Option Fact) := ∀ v, f = some v → Tracked code v.table

private theorem put_table (f : Option Fact) (op) (hit : VacantSuffix.put? f op = some v) :
    ∃ old, f = some old ∧ old.table = v.table := by
  cases f
  · contradiction
  rename_i old
  unfold VacantSuffix.put? at hit
  simp only [bind,Option.bind] at hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  cases hit
  exact ⟨old,rfl,rfl⟩

theorem Seeded.effect {pc : Nat} (old : Seeded code f) (hit : code[pc]? = some (.step op y n)) :
    Seeded code (VacantSuffix.effect f side op plan).join := by
  have keep : Seeded code (VacantSuffix.retain f plan side op) := by
    intro v eq
    cases f <;> try contradiction
    unfold VacantSuffix.retain Option.filter at eq
    simp only at eq
    split at eq <;> first | exact old v eq | contradiction
  intro v eq
  unfold VacantSuffix.effect at eq
  split at eq
  · cases side <;> try contradiction
    cases eq
    exact initialized hit
  · split at eq
    · rename_i next put
      cases side <;> try contradiction
      cases eq
      obtain ⟨base,source,table⟩ := put_table _ _ put
      rw [←table]
      exact old _ source
    exact keep _ eq
  exact keep _ eq

theorem Seeded.edge (old : Seeded code f) (member : (dst,out) ∈ Flat.edges (Vacancies.transfer g) code pc f) : Seeded code out := by
  unfold Flat.edges at member
  split at member <;> try contradiction
  rename_i ins hit
  unfold Vacancies.transfer VacantSuffix.outcomes at member
  split at member
  · cases List.mem_singleton.mp member; exact old
  · rcases List.mem_cons.mp member with eq | rest
    · cases eq; exact old.effect hit
    split at rest <;> try contradiction
    obtain ⟨_,take,eq⟩ := List.mem_map.mp rest
    cases eq
    have valid := old.effect (side:=false) (plan:=g.plan) hit
    rwa [Option.mem_def.mp (Option.mem_toList.mp take)] at valid
  contradiction

private noncomputable def restrict (code : Array Instr) (a : Flat.AtPC Fact) (pc : Nat) : Option (Option Fact) := by
  classical exact if ∀ f, a pc = some f → Seeded code f then a pc else none

private theorem kept : restrict code a pc = some f ↔ a pc = some f ∧ Seeded code f := by
  classical
  unfold restrict
  constructor
  · intro hit
    split at hit <;> try contradiction
    rename_i all
    exact ⟨hit,all _ hit⟩
  rintro ⟨hit,yes⟩
  simp [hit,yes]

private theorem narrower (accept : Flat.Accepts a pc f) (ok : Seeded code f) : Flat.Accepts (restrict code a) pc f := by
  obtain ⟨v,hit,fit⟩ := accept
  refine ⟨v,kept.mpr ⟨hit,?_⟩,fit⟩
  rcases fit with rfl | rfl
  · intro v eq; contradiction
  exact ok

private theorem restrict_solution (s : Vacancies.Solution g code a) : Vacancies.Solution g code (restrict code a) := by
  constructor
  · intro hi
    exact narrower (s.entry hi) (by intro v eq; contradiction)
  intro pc f valid dst out edge
  obtain ⟨hit,ok⟩ := kept.mp valid
  obtain ⟨hi,accept⟩ := s.next pc f hit dst out edge
  exact ⟨hi,narrower accept (ok.edge edge)⟩

theorem seeded (best : Vacancies.PrincipalFacts g code a) (hi : i < code.size) (hit : a i = some f) : Seeded code f := by
  obtain ⟨w,use,_⟩ := best.2 _ (restrict_solution best.1) _ hi _ hit
  obtain ⟨eq,ok⟩ := kept.mp use
  cases Option.some.inj (eq.symm.trans hit)
  exact ok

private theorem moves (eq : ∀ pc : Nat, (a : Array Instr)[pc]?.map Instr.successors = (b : Array Instr)[pc]?.map Instr.successors)
    (h : ProcFlow.Visited a pc) : ProcFlow.Visited b pc := by
  induction h with
  | entry => exact .entry
  | @edge pc _ _ _ fetch step ih =>
    have take := (eq pc).symm
    rw [fetch] at take
    obtain ⟨_,hit,agree⟩ := Option.map_eq_some.mp take
    exact ih.edge hit (by rwa [agree])

theorem visits (h : Allocation.Allocates before after) : ProcFlow.Visited before pc ↔ ProcFlow.Visited after pc :=
  ⟨moves (fun pc => (h.successors pc).symm),moves h.successors⟩

structure SameFlow (src dst : Env) (before after : Array Instr) : Prop where
  size : before.size = after.size
  tracked : CallFrame.tracked before = CallFrame.tracked after
  visits : ∀ pc, ProcFlow.Visited before pc ↔ ProcFlow.Visited after pc
  edges : ∀ pc f, ProcFlow.Visited before pc → Seeded before f → Flat.edges (Vacancies.transfer src) before pc f = Flat.edges (Vacancies.transfer dst) after pc f

theorem SameFlow.symm (h : SameFlow src dst before after) : SameFlow dst src after before :=
  ⟨h.size.symm,h.tracked.symm,fun pc => (h.visits pc).symm,fun pc f seen ok =>
    (h.edges pc f ((h.visits pc).mpr seen) (by simpa only [Seeded,Tracked,h.tracked] using ok)).symm⟩

private theorem SameFlow.solution (h : SameFlow src dst before after) (best : Vacancies.PrincipalFacts src before a) :
    Vacancies.Solution dst after a := by
  constructor
  · rw [←h.size]; exact best.1.entry
  intro pc f hit k v edge
  have inside : pc < before.size := by
    by_cases ok : pc < after.size
    · rwa [h.size]
    simp [Flat.edges,Array.getElem?_eq_none (by omega : after.size ≤ pc)] at edge
  rw [←h.edges pc f (best.visited inside hit) (seeded best inside hit)] at edge
  rw [←h.size]; exact best.1.next pc f hit k v edge

theorem SameFlow.principal (h : SameFlow src dst before after) (best : Vacancies.PrincipalFacts src before a) :
    Vacancies.PrincipalFacts dst after a := by
  have sol := h.solution best
  refine ⟨sol,?_⟩
  intro b valid pc hi u hit
  obtain ⟨_,run,less⟩ := Flat.solve_finer VacantSuffix.outcomes_monotone valid (by omega)
  have back := h.symm.solution (Flat.principal VacantSuffix.outcomes_monotone run)
  obtain ⟨v,read,fit⟩ := best.2 _ back pc (h.size ▸ hi) u hit
  obtain ⟨w,at_,fit'⟩ := less _ hi _ read
  exact ⟨w,at_,fit.trans fit'⟩

end ViveProofs.Typing.Producer.Tables
