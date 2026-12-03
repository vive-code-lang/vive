-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Copies.Projection

namespace ViveProofs.Scheduling.Copies
open Vive.Core Reference
open Relabel

section
variable {name : String → String} {q r : CheckedProc}

private abbrev Rebased (name : String → String) (q r : CheckedProc) :=
  ∀ i : Nat, r.code[i]? = q.code[i]?.map (redirect name)

private theorem call (cells : Rebased name q r) (found : Parallel.callAt q i = .ok (n,ts,args,y,z)) :
    Parallel.callAt r i = .ok (name n,ts,args,y,z) := by
  unfold Parallel.callAt at found ⊢
  split at found <;> try contradiction
  rename_i hit
  cases found
  rw [cells,hit]; rfl

private theorem sameEdge (ins : Instr) :
    Parallel.Site.forbidden (restore name s) (redirect name ins,i) = Parallel.Site.forbidden s (ins,i) := by
  unfold redirect; split <;> rfl

private theorem outside (cells : Rebased name q r) (s : Parallel.Site) :
    Parallel.outside r (restore name s) = Parallel.outside q s := by
  have arr : r.code = q.code.map (redirect name) := Array.ext_getElem? (fun i => by rw [cells,Array.getElem?_map])
  unfold Parallel.outside
  rw [arr,Array.toList_map,List.zipIdx_map,List.any_map]
  congr 1
  funext pair
  obtain ⟨_,_⟩ := pair
  exact sameEdge _

private theorem proceeds (head : r.decl.body = q.decl.body) (cells : Rebased name q r)
    (found : Parallel.site q pc = .ok s) : Parallel.site r pc = .ok (restore name s) := by
  unfold Parallel.site at found ⊢
  split at found <;> try contradiction
  rename_i _ leftPC unstarted gate
  obtain ⟨⟨left,lt,xs,ry,rn⟩,l,run⟩ := Result.bind_ok found
  obtain ⟨⟨right,ts,ys,both,leftOnly⟩,y,run⟩ := Result.bind_ok run
  obtain ⟨⟨_,_,_,rightOnly,neither⟩,n,run⟩ := Result.bind_ok run
  simp only [bind,Except.bind,pure,Except.pure] at run
  split at run <;> try contradiction
  rename_i eq
  simp only [Bool.and_eq_true,beq_iff_eq] at eq
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
  split at run <;> try contradiction
  rename_i unique
  split at run <;> try contradiction
  rename_i ok
  split at run <;> try contradiction
  rename_i sep
  split at run <;> try contradiction
  rename_i good
  split at run <;> try contradiction
  rename_i no
  cases run
  let base : Parallel.Site := ⟨pc,⟨left,xs,lt⟩,⟨right,ys,ts⟩,leftPC,ry,rn,both,leftOnly,rightOnly,neither,unstarted,sep⟩
  have pass : ¬Parallel.outside r (restore name base) := (outside cells base).symm ▸ no
  simp only [cells,gate,Option.map,redirect,call cells l,call cells y,call cells n,bind,Except.bind,pure,Except.pure,
    beq_self_eq_true,Bool.true_and,↓reduceIte,unique,ok,sep,↓reduceDIte,head]
  dsimp only [restore,base] at pass
  simp only [List.any_cons,List.any_nil,Parallel.Site.inside] at good ⊢
  simp only [good,pass,↓reduceIte]
  rfl

end

theorem Projection.forks (b : Projection copies original) (q : CheckedProc) (h : q ∈ copies.procs)
    (site : Parallel.site q pc = .ok s) : Parallel.site (b.proc q) pc = .ok (restore b.name s) :=
  proceeds (by rw [b.header]) (b.code q h) site

end ViveProofs.Scheduling.Copies
