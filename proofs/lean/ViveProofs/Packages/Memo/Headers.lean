-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.ProcedureNames
import ViveProofs.Packages.Enumeration

/-! Cached or freshly checked local bodies implement the declared
    call contract when the cache uses the current declaration and
    refinement preserves its contract. -/
namespace ViveProofs.Packages.Memo
open Vive.Core Admission

abbrev Refine := CheckedProc → Std.HashSet String → Result CheckedProc

def Refines (f : Refine) := ∀ q ns r, f q ns = .ok r → contract r.decl = contract q.decl

structure Issued (m : Admission.Memo) : Prop where
  restore : ∀ k calls q, m.restore k calls = some q → contract q.decl = contract k.decl
  refine : Refines m.refine

def Describes (records : List Record) (m : Admission.Member) :=
  contract m.checked.decl = declaredContract records m.signature

theorem Describes.name (h : Describes records m) : m.checked.decl.name = m.signature.name := by
  unfold Describes declaredContract at h
  split at h <;> have eq := congrArg Proc.name h <;> exact eq

private theorem fresh {c : Bodies} (run : c.admit b plan = .ok q) : q.decl = b.decl := by
  simp only [Bodies.admit] at run
  split at run
  · cases Except.ok.inj run; rfl
  · cases e : Check.flow c.program b.input b.code c.withoutErr plan <;> rw [e] at run
    · contradiction
    · cases Except.ok.inj run; rfl

private theorem key : (inputs p callee quiet d body code used).decl = d := by
  unfold inputs
  simp only [Id.run,pure_bind]
  rfl

theorem Issued.entry {c : Bodies} (h : Issued m) (ok : c.cached m sig (.ok b) = .ok row) :
    row.member.signature = sig ∧ contract row.member.checked.decl = contract b.decl := by
  unfold Bodies.cached at ok
  simp only [pure_bind] at ok
  obtain ⟨_,r,ok⟩ := Result.bind_ok ok
  cases Except.ok.inj r
  obtain ⟨q,read,ok⟩ := Result.bind_ok ok
  obtain ⟨v,ran,done⟩ := Result.bind_ok ok
  cases done
  refine ⟨rfl,(h.refine _ _ _ ran).trans ?_⟩
  cases e : m.restore _ _ <;> rw [e] at read
  · exact congrArg contract (fresh read)
  · cases read
    exact (h.restore _ _ _ e).trans (congrArg contract key)

private theorem grouped {as : List α} (f : α → β) : as.zip (as.map f) = as.map fun x => (x,f x) := by
  induction as with | nil => rfl | cons x rest ih => simp [ih]

theorem Issued.rows {rows : List Row} {ps : List CheckedProc} (good : Issued memo) (p : Program) (locals : List Proc)
    (done : (prepareBodies p locals scope methods imports).check locals (some memo) excluded = .ok (ps,rows)) :
    rows.map (·.member.signature) = locals ∧ rows.map (·.member.checked) = ps ∧
      ∀ row ∈ rows, Describes p.records row.member := by
  let batch := prepareBodies p locals scope methods imports
  let calls := localCalls p locals scope methods imports
  let read := fun (d : Proc) => (resolveBody p calls methods d).map (Body.elaborate batch.callees batch.withoutErr)
  have inputs : batch.resolved = locals.map read := by
    simp only [batch,read,prepareBodies,resolveBodies,calls,List.map_map,Function.comp_def]
  obtain ⟨rs,compiled,output⟩ := Result.bind_ok done
  obtain ⟨eq,ek⟩ := Prod.mk.inj (Except.ok.inj output)
  subst ps
  subst rows
  let take := fun r : Proc × Result Body => batch.cached memo r.1 r.2
  change (locals.zip batch.resolved).mapM take = .ok rs at compiled
  rw [inputs,grouped] at compiled
  have row (d v) (yes : take (d,read d) = .ok v) :
      v.member.signature = d ∧ Describes p.records v.member := by
    change batch.cached memo d (read d) = .ok v at yes
    cases src : resolveBody p calls methods d with
    | error msg => simp [Bodies.cached,read,src,Except.map,bind,Except.bind] at yes
    | ok b =>
      simp only [read,src,Except.map] at yes
      obtain ⟨n,chk⟩ := good.entry yes
      refine ⟨n,?_⟩
      rw [Describes,n]
      exact chk.trans (b.elaborate_contract.trans (resolveBody_contract src))
  refine ⟨?_,rfl,?_⟩
  · have eq := map_projection (a := id) (b := fun r => r.member.signature) compiled (fun d v m => (row d v m).1)
    simpa using eq
  · intro v m
    obtain ⟨_,k,hit⟩ := (mapM_iff compiled).mp m
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp k
    exact (row r v hit).2

end ViveProofs.Packages.Memo
