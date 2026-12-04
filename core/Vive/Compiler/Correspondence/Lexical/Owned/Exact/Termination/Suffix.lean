-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths.Infinite

/-!
# Replaying the suffix after a legal history

The replies of the prefix have already been observed. Each
query for the entire invocation continues at the remaining
protocol with just the additional replies. An infinite silent
search would also have to continue at this same suffix.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination

open Core Reference Marked Paths
open Vive.Analysis (Infinite)

variable {p : Program}

structure Suffix (p : Program) (f : Focus σ) (loop : Option Protocol) (env : Tape) (plan : Protocol) : Prop where
  silent : ∀ {body rs}, p.plan f.name = some body → Infinite Silent ⟨none,⟨f.args,[]⟩,body,f.prior ++ rs⟩ →
    Infinite Silent ⟨loop,env,plan,rs⟩
  more : ∀ {rs point}, p.Next f.name f.args (f.prior ++ rs) point → Seeks p.contracts (p.contracts f.name) loop env plan rs point

theorem Suffix.search (s : Suffix p f loop env plan) (found : Searching p f) : Infinite Silent ⟨loop,env,plan,[]⟩ := by
  obtain ⟨body,hit,go⟩ := found
  exact s.silent hit (by simpa using go)

theorem Suffix.current (s : Suffix p f loop env plan) (run : f.next p point) :
    Seeks p.contracts (p.contracts f.name) loop env plan [] point :=
  s.more (by simpa [Focus.next] using run)

theorem Suffix.target (s : Suffix p f loop env (.call t xs k)) (req : f.next p (.request name payload)) : t = name := by
  cases s.current req
  rfl

theorem Suffix.call (s : Suffix p f loop env (.call t xs k)) :
    Suffix p (f.received r m h) loop (Exact.received env r) (k r.ok) := by
  constructor
  · intro body tail hit run
    have next := s.silent (rs := r::tail) hit (by simpa [Focus.received] using run)
    obtain ⟨_,one,more⟩ := next.tail
    cases one
    exact more
  · intro tail point run
    have next := s.more (rs := r::tail) (point := point) (by simpa [Focus.received] using run)
    cases next with
    | call _ rest => exact rest

theorem Suffix.test {t : Test} (s : Suffix p f loop env (.test t k)) (bit : t.value env = some b) :
    Suffix p f loop env (k b) := by
  constructor
  · intro body tail hit run
    obtain ⟨_,one,more⟩ := (s.silent hit run).tail
    cases one with
    | test key => cases Option.some.inj (key.symm.trans bit); exact more
  · intro tail point run
    cases s.more run with
    | test found rest => cases Option.some.inj (found.symm.trans bit); exact rest

theorem Suffix.enter (s : Suffix p f loop env (.enter xs k)) :
    Suffix p f (some (round xs k)) ⟨capture env xs.values,[]⟩ (round xs k) := by
  constructor
  · intro body tail hit run
    obtain ⟨_,one,more⟩ := (s.silent hit run).tail
    cases one
    exact more
  · intro tail point run
    cases s.more run with
    | enter rest => exact rest

theorem Suffix.again (s : Suffix p f (some body) env (.again bs)) :
    Suffix p f (some body) ⟨capture env (nextBindings bs),[]⟩ body := by
  constructor
  · intro _ _ hit run
    obtain ⟨_,one,more⟩ := (s.silent hit run).tail
    cases one
    exact more
  · intro tail point run
    cases s.more run with
    | again rest => exact rest

theorem Suffix.required (s : Suffix p f loop env plan) (inf : Diverges p supply busy f) :
    Infinite Silent ⟨loop,env,plan,[]⟩ ∨ ∃ t xs, Seeks p.contracts (p.contracts f.name) loop env plan [] (.request t xs) := by
  rcases inf.more with (forever | ⟨_,_,req,_⟩) | ⟨_,_,step,_⟩
  · exact .inl (s.search forever)
  · exact .inr ⟨_,_,s.current req⟩
  · right
    cases step <;> exact ⟨_,_,s.current (by assumption)⟩

theorem Suffix.start (authored : p.plan n = some body) : Suffix p (Focus.start n args m h) none ⟨args,[]⟩ body := by
  constructor
  · intro _ _ found run
    cases Option.some.inj (found.symm.trans authored)
    exact run
  · rintro _ _ ⟨_,found,requested⟩
    cases Option.some.inj (found.symm.trans authored)
    exact requested

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination
