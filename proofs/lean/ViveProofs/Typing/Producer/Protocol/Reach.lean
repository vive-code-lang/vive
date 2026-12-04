-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Protocol.Edges

/-! Protocol assignment survives dropping unused workers. Only callees at visited instructions must remain linked. -/
namespace ViveProofs.Typing.Producer.Protocol

open Vive.Core

open Typing (Grants Arrives Protocols Authorized Fork)
open ProcFlow (Visited)
open Capabilities (Projection)
open Classical

/-- The witness table for a retained body needs entries only at
    instructions reachable in its ordinary control graph. -/
private noncomputable def keep (q : CheckedProc) (held : Grants) : Nat→Grants
  | 0 => held
  | i+1 => let row := keep q held i; if Visited q.code i then row else row.erase i

private theorem keep_eq (pc : Nat) (q : CheckedProc) (hold : Grants) (limit : Nat) :
    (keep q hold limit)[pc]? = if pc < limit ∧ ¬Visited q.code pc then none else hold[pc]? := by
  induction limit with
  | zero => simp [keep]
  | succ n ih =>
    by_cases same : pc = n
    · subst n
      by_cases got : Visited q.code pc <;> simp [keep,got,ih]
    have iff_ : (pc < n+1) = (pc < n) := propext (by omega)
    by_cases got : Visited q.code n <;> simp [keep,got,ih,iff_,Ne.symm same,Std.HashMap.getElem?_erase]

noncomputable def restrict (q : CheckedProc) (held : Grants) := keep q held q.code.size

theorem obtain_ (hi : pc < q.code.size) (got : (restrict q held)[pc]? = some g) :
    Visited q.code pc ∧ held[pc]? = some g := by
  rw [restrict,keep_eq] at got
  by_cases v : Visited q.code pc <;> simp [hi,v] at got
  exact ⟨v,got⟩

theorem enters (mem : Visited q.code pc) (ok : Arrives q held pc g) : Arrives q (restrict q held) pc g := by
  simpa [Arrives,restrict,keep_eq,mem] using ok

private theorem fork_live (here : Visited q.code pc) (hit : Parallel.site q pc = .ok site) (ok : Fork p q held site g) :
    Fork p q (restrict q held) site g := by
  obtain ⟨_,_,_,dest,refusal⟩ := arms here hit
  obtain ⟨l,le_,r,ri,frame,split_,left,right,next,reject⟩ := ok
  refine ⟨l,le_,r,ri,frame,split_,left,right,fun a b=>?_,fun fail=>enters refusal (reject fail)⟩
  obtain ⟨v,got,pass⟩ := next a b
  exact ⟨v,got,enters (dest _ _) pass⟩

private theorem step_live (here : Visited q.code pc) (fetch : q.code[pc]? = some ins) (ok : Authorized p q pc held faults g ins) :
    Authorized p q pc (restrict q held) faults g ins := by
  cases ins with
  | ret _ | fault => exact ok
  | jump dst => exact enters (here.edge fetch List.mem_cons_self) ok
  | step op y n =>
    have pos := yes here fetch
    have neg := no here fetch
    cases op <;> try exact ⟨enters pos ok.1,fun active=>enters (neg active) (ok.2 active)⟩
    case protocol op =>
      obtain ⟨next_,run,a,b⟩ := ok
      exact ⟨next_,run,fun x take=>enters pos (a x take),fun x take=>enters (neg (failure run take)) (b x take)⟩
    case call =>
      obtain ⟨t,look,part,parts,fit,park,returns,windows⟩ := ok
      refine ⟨t,look,part,parts,fit,park,fun b=>?_,fun sub=>enters (neg rfl) (windows sub)⟩
      obtain ⟨next,hit,going⟩ := returns b
      refine ⟨next,hit,enters ?_ going⟩
      cases b
      · exact neg rfl
      exact pos
    case joinStart =>
      obtain ⟨site,hit,allow⟩ := ok
      have got : Parallel.site q pc = .ok site := by cases e : Parallel.site q pc <;> simp_all [Except.toOption]
      exact ⟨site,hit,fork_live here got allow⟩

theorem restrict_grants (h : Protocols p q held faults) : Protocols p q (restrict q held) faults := by
  obtain ⟨entry,first,step⟩ := h
  refine ⟨entry,fun b=>enters .entry (first b),fun pc hi g got=>?_⟩
  obtain ⟨v,prev⟩ := obtain_ (List.mem_range.mp hi) (Option.mem_toList.mp got)
  obtain ⟨ins,hit,ok⟩ := step pc hi g (Option.mem_toList.mpr prev)
  exact ⟨ins,hit,step_live v hit ok⟩

theorem transport (project : Projection p graph) (worker : KeyLower.Rescoped a q) (ok : Protocols p a held f)
    (links : LiveCalls graph q) : ∃ table, Protocols graph q table f := by
  have aligned : q.code = a.code := congrArg SSA.Graph.frame worker.body.2
  refine ⟨_,project.active (restrict_grants ok) worker (fun pc ins g fetch entry=>?_)⟩
  have hi := (Array.getElem?_eq_some_iff.mp fetch).1
  rw [aligned] at hi
  have reached := (obtain_ hi entry).1
  rw [←aligned] at reached
  exact LiveCalls.connected links reached fetch

end ViveProofs.Typing.Producer.Protocol
