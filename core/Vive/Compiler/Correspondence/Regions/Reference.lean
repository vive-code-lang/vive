-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Regions
import Vive.Core.Reference.Provider.Call

/-! A target region starts at a Reference state. Its host state can
    include the observations of arbitrary providers. During ordinary
    instructions every provider agrees on the unique next state. -/
namespace Vive.Compiler.Correspondence.Region.Reference
open Vive.Core Vive.Core.Reference

abbrev State (σ : Type) := Machine.Next × σ

def step (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) :
    Region Empty (State σ) (State σ)
  | (.next f ks m,h), events, (next,h') => events = [] ∧ Provider.Step p policy oracle f ks m h next h'
  | (.stop ..,_), _, _ => False

def ended : State σ → Prop
  | (.stop ..,_) => True
  | _ => False

def machine (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) : Region.Machine Empty (State σ) :=
  ⟨step p policy oracle, ended⟩

theorem stopped (h : ended x) : ¬step p policy oracle x events y := by
  rcases x with ⟨x,h₁⟩
  cases x <;> simp_all [ended, step]

variable {p : Checked} {policy : RunPolicy} {oracle : Provider.Oracle σ}

theorem of_execution (run : Provider.Execution p policy oracle f ks mem start result out host) :
    ∃ n, Walk (step p policy oracle) n (.next f ks mem, start) [] (.stop result out, host) := by
  induction run with
  | stop last => exact ⟨1,Walk.cons (left := []) ⟨rfl,last⟩ .nil⟩
  | next first _ ih =>
    obtain ⟨n,path⟩ := ih
    exact ⟨n+1,Walk.cons (left := []) ⟨rfl,first⟩ path⟩

private theorem empty (h : ended x) (path : Walk (step p policy oracle) n x ev y) : x = y := by
  cases path with
  | nil => rfl
  | cons a _ => exact (stopped h a).elim

theorem execution (path : Walk (step p policy oracle) n (.next f ks mem, start) events (.stop result out, host)) :
    Provider.Execution p policy oracle f ks mem start result out host := by
  induction n generalizing f ks mem start events with
  | zero => cases path
  | succ n ih =>
    cases path with
    | @cons x left y right _ _ first rest =>
      rcases y with ⟨y,s⟩
      cases y with
      | stop answer last =>
        cases empty (x := (.stop answer last,s)) True.intro rest
        exact .stop first.2
      | next g stack m => exact .next first.2 (ih rest)

theorem execution_iff :
    Provider.Execution p policy oracle f ks mem start result out host ↔
      ∃ n, Walk (step p policy oracle) n (.next f ks mem,start) [] (.stop result out,host) :=
  ⟨of_execution, fun ⟨_,w⟩ => execution w⟩

theorem exec_iff :
    (∃ fuel, Machine.exec p policy fuel f ks mem = .ok (result,out)) ↔
      ∃ n, Walk (step p policy Provider.closed) n (.next f ks mem,()) [] (.stop result out,()) := by
  rw [←execution_iff]
  exact ⟨fun ⟨_,w⟩ => .of_exec w, fun w => w.closed.2⟩

/-- A span of instructions for which Reference itself determines every step. -/
inductive Span (p : Checked) (policy : RunPolicy) : Nat → Machine.Next → Machine.Next → Prop where
  | nil : Span p policy 0 x x
  | next (actual : Machine.advance p policy f ks m = .ok y) (rest : Span p policy n y z) :
      Span p policy (n+1) (.next f ks m) z

theorem Span.append (a : Span p policy n x y) (b : Span p policy k y z) : Span p policy (n+k) x z := by
  induction a with
  | nil => simpa using b
  | next h _ ih => simpa only [Nat.succ_add] using Span.next h (ih b)

theorem Span.walk (run : Span p policy n x y) :
    Walk (step p policy oracle) n (x,host) [] (y,host) := by
  induction run with
  | nil => exact .nil
  | next h _ ih => exact Walk.cons (left := []) ⟨rfl,.ordinary h⟩ ih

theorem Span.cut (run : Span p policy n x y)
    (path : Walk (step p policy oracle) k (x,host) trace z) (done : ended z) :
    ∃ j, k = n+j ∧ Walk (step p policy oracle) j (y,host) trace z := by
  induction run generalizing k trace with
  | nil => exact ⟨k,by simp,path⟩
  | next ran _ ih =>
    cases path with
    | nil => cases done
    | @cons _ _ y _ _ _ first rest =>
      rcases y with ⟨y,h⟩
      obtain ⟨rfl,s⟩ := first
      cases s with
      | foreign call => exact (call.no_ordinary _ _ ran).elim
      | ordinary actual =>
        cases Except.ok.inj (ran.symm.trans actual)
        obtain ⟨j,k,r⟩ := ih rest
        exact ⟨j,by omega,r⟩

/-- Pure source operations can span zero or more ordinary instructions.
    Any longer execution with a provider must follow the same prefix. -/
theorem determined {pre : α → State σ → Prop} {post : β → State σ → Prop}
    (runs : ∀ {a x host}, pre a (x,host) → ∃ n y, Span p policy n x y ∧ post (f a) (y,host) ∧ k ≤ n) :
    Matches (machine p policy oracle) pre (.pure f) post k where
  forward := by
    rintro a ⟨x,h⟩ _ _ ready ⟨rfl,rfl⟩
    obtain ⟨n,y,span,out,bound⟩ := runs ready
    exact ⟨n,_,span.walk,out,bound⟩
  backward := by
    rintro a ⟨x,h⟩ n trace z ready path terminal
    obtain ⟨l,y,span,out,bound⟩ := runs ready
    obtain ⟨j,count,rest⟩ := span.cut path terminal
    exact ⟨f a,l,_,[],j,trace,⟨rfl,rfl⟩,out,span.walk,rest,count,rfl,bound⟩

end Vive.Compiler.Correspondence.Region.Reference
