-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Requests

/-! An instruction prefix in a callee either remains there or has
    already returned to its caller. Removing the saved continuation
    exposes the same pending instruction and its prepared inputs. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
namespace Requested
open Core Core.Reference
open Region.Reference (World Local activation actual)
open Region (Walk)
open Region.Reference (step withStack ended)
open Machine (Continuation)

theorem split_stack (x : Region.Reference.State σ) (tail : List Continuation)
    (h : Walk (step p policy oracle) n (withStack tail x) events z) :
    (∃ y, ¬ended y ∧ Walk (step p policy oracle) n x events y ∧ withStack tail y = z) ∨
    (∃ i y j, ended y ∧ Walk (step p policy oracle) i x [] y ∧
      Walk (step p policy oracle) j (withStack tail y) events z ∧ n = i+j) := by
  induction n generalizing x events with
  | zero =>
    cases h
    rcases x with ⟨x,a⟩
    cases x with
    | stop r m => exact .inr ⟨0,(.stop r m,a),0,True.intro,.nil,.nil,rfl⟩
    | next f ks m => exact .inl ⟨(.next f ks m,a),id,.nil,rfl⟩
  | succ n ih =>
    rcases x with ⟨x,a⟩
    cases x with
    | stop r m => exact .inr ⟨0,(.stop r m,a),n+1,True.intro,.nil,h,by omega⟩
    | next f ks m =>
      cases h with
      | @cons _ _ y _ _ _ s rest =>
        rcases y with ⟨y,b⟩
        obtain ⟨rfl,raw⟩ := s
        obtain ⟨v,ran,rfl⟩ := Provider.Step.under_iff.mp raw
        rcases ih (_,b) rest with ⟨val,first,path,eq⟩|⟨i,out,j,done,u,v,count⟩
        · exact .inl ⟨val,first,Walk.cons (left := []) ⟨rfl,ran⟩ path,eq⟩
        · exact .inr ⟨i+1,out,j,done,Walk.cons (left := []) ⟨rfl,ran⟩ u,v,by omega⟩

variable {oracle : Provider.Oracle σ}

theorem descend (s : f.proc.code[f.pc]? = some (.step (.call n types args windows) yes no))
    (prep : prepareCall f.slots args windows = .ok (some (values,parents))) (found : Machine.findProc p n = .ok proc)
    (local_ : proc.decl.nativeLeaf = none) :
    ∃ k, Provider.Step p policy oracle f [] mem host (.next (Machine.frame proc values) [k] mem) host :=
  ⟨Region.Reference.saved f args parents yes no,.ordinary (by
    simp [Machine.advance,s,prep,found,local_,Region.Reference.saved,bind,Except.bind,pure,Except.pure])⟩

theorem descended (h : Provider.Step p policy oracle f [] mem host (.next g [k] out) last) :
    ∃ n types args windows yes no values parents proc, f.proc.code[f.pc]? = some (.step (.call n types args windows) yes no) ∧
      prepareCall f.slots args windows = .ok (some (values,parents)) ∧ Machine.findProc p n = .ok proc ∧
      proc.decl.nativeLeaf = none ∧ g = Machine.frame proc values ∧ out = mem ∧ last = host := by
  cases h with
  | foreign call => cases call
  | ordinary ran =>
    unfold Machine.advance at ran
    split at ran <;> try contradiction
    split at ran
    · cases ran
    · cases ran
    · cases ran
    · rename_i name ts ids windows yes no eq
      obtain ⟨_,pre,t⟩ := Result.bind_ok ran
      split at t
      · obtain ⟨_,found,r⟩ := Result.bind_ok t
        split at r <;> cases r
        refine ⟨name,ts,ids,windows,yes,no,_,_,_,?_,pre,found,?_,rfl,rfl,rfl⟩ <;> simp_all
      · cases t
    · obtain ⟨_,_,k⟩ := Result.bind_ok ran
      cases k

end Requested

end SmallStep

end Vive.Compiler.Correspondence.Lexical
