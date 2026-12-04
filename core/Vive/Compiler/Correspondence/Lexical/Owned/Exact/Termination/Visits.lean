-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths.Infinite
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Program

/-!
# Strong normalization within a source invocation

`Visits` follows any sequence of returned values and outcome bits.
A request must be admissible under the enclosing call hierarchy.
The proof descends through tests, saved lexical bindings and
loop restorations. It is independent of supplied memory and
responses. In particular, no legal finite history can initiate an
infinite silent search in a normalized invocation.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination

open Core Reference Marked Paths
open Vive.Analysis (Infinite)
open Owned.Results (Permits)

def Legal (history : List Exchange) := ∀ r ∈ history, Permits r.name r.ok

theorem Legal.record (valid : Legal xs) (seen : Permits r.name r.ok) : Legal (xs ++ [r]) :=
  List.forall_mem_append.mpr ⟨valid,by simpa using seen⟩

def AcceptsName (permit : String → Prop) : Target → Prop
  | .procedure n => permit n
  | _ => True

inductive Visits (permit : String → Prop) : Option Protocol → Tape → Protocol → Prop where
  | free : Visits permit loop env .free
  | unsupported : Visits permit loop env (.unsupported why)
  | returns : Visits permit loop env (.returns bit bs)
  | call (allowed : AcceptsName permit t) (more : ∀ (r : Exchange), Permits t r.ok → Visits permit loop (Exact.received env r) (k r.ok)) :
      Visits permit loop env (.call t xs k)
  | test {t : Test} (more : ∀ b, t.value env = some b → Visits permit loop env (k b)) :
      Visits permit loop env (.test t k)
  | enter (more : Visits permit (some (round xs k)) ⟨capture env xs.values,[]⟩ (round xs k)) :
      Visits permit loop env (.enter xs k)
  | again (more : Visits permit (some body) ⟨capture env (nextBindings bs),[]⟩ body) :
      Visits permit (some body) env (.again bs)

theorem Visits.search (run : Visits permit loop env plan) (legal : Legal history) : ¬ Infinite Silent ⟨loop,env,plan,history⟩ := by
  induction run generalizing history <;> intro diverges
  all_goals obtain ⟨_,step,later⟩ := diverges.tail
  all_goals cases step
  case call.intro.intro.call key =>
    obtain ⟨one,tail⟩ := List.forall_mem_cons.mp legal
    rw [key] at one
    apply_assumption <;> assumption
  all_goals apply_assumption <;> assumption

/-- A normalized invocation cannot diverge under arbitrary partial
    supplies, provided the named opaque procedures do not diverge. -/
def Settled (p : Program) (safe : String → Prop) (name : String) :=
  ∀ {σ} (supply : Supply σ) (busy : Unbounded σ), (∀ n, safe n → ∀ xs m h, ¬ busy n xs m h) →
    ∀ args m h, ¬ Diverges p supply busy (Focus.start name args m h)

def AllowsCall (p : Program) (safe : String → Prop) (name : String) :=
  ((p.definition name).isSome → Settled p safe name) ∧ (p.definition name = none → safe name)

variable {p : Program}

structure Suffix (p : Program) (f : Focus σ) (loop : Option Protocol) (env : Tape) (plan : Protocol) : Prop where
  lawful : Legal f.prior
  quiet : ∀ body, p.plan f.name = some body → ∀ rs, Legal rs → ¬ Infinite Silent ⟨none,⟨f.args,[]⟩,body,rs⟩
  more : ∀ {rs point}, p.Next f.name f.args (f.prior ++ rs) point → Seeks p.contracts (p.contracts f.name) loop env plan rs point

theorem Suffix.finite (s : Suffix p f loop env plan) : ¬ Searching p f :=
  fun ⟨body,h,run⟩ => s.quiet body h _ s.lawful run

theorem Suffix.current (s : Suffix p f loop env plan) (run : f.next p point) :
    Seeks p.contracts (p.contracts f.name) loop env plan [] point :=
  s.more (by simpa [Focus.next] using run)

theorem Suffix.target (s : Suffix p f loop env (.call t xs k)) (req : f.next p (.request name payload)) : t = name := by
  cases s.current req
  rfl

theorem Suffix.call (s : Suffix p f loop env (.call t xs k)) (seen : Permits r.name r.ok) :
    Suffix p (f.received r m h) loop (Exact.received env r) (k r.ok) := by
  refine ⟨s.lawful.record seen,s.quiet,?_⟩
  intro tail point run
  have next := s.more (rs := r::tail) (point := point) (by simpa [Focus.received] using run)
  cases next with
  | call _ rest => exact rest

theorem Suffix.test {t : Test} (s : Suffix p f loop env (.test t k)) (bit : t.value env = some b) :
    Suffix p f loop env (k b) := by
  refine ⟨s.lawful,s.quiet,?_⟩
  intro tail point run
  cases s.more run with
  | test found rest => cases Option.some.inj (found.symm.trans bit); exact rest

theorem Suffix.enter (s : Suffix p f loop env (.enter xs k)) :
    Suffix p f (some (round xs k)) ⟨capture env xs.values,[]⟩ (round xs k) := by
  refine ⟨s.lawful,s.quiet,?_⟩
  intro tail point run
  cases s.more run with
  | enter rest => exact rest

theorem Suffix.again (s : Suffix p f (some body) env (.again bs)) :
    Suffix p f (some body) ⟨capture env (nextBindings bs),[]⟩ body := by
  refine ⟨s.lawful,s.quiet,?_⟩
  intro tail point run
  cases s.more run with
  | again rest => exact rest

theorem Suffix.required (s : Suffix p f loop env plan) (inf : Diverges p supply busy f) :
    ∃ t xs, Seeks p.contracts (p.contracts f.name) loop env plan [] (.request t xs) := by
  rcases inf.more with (quiet | ⟨_,_,req,_⟩) | ⟨_,_,step,_⟩
  · exact (s.finite quiet).elim
  · exact ⟨_,_,s.current req⟩
  · cases step <;> exact ⟨_,_,s.current (by assumption)⟩

theorem Visits.stops (ok : Visits (AllowsCall p safe) loop env plan) (s : Suffix p f loop env plan)
    (bounded : ∀ n, safe n → ∀ xs m h, ¬ busy n xs m h) : ¬ Diverges p supply busy f := by
  intro inf
  induction ok generalizing f with
  | free | unsupported | returns =>
    obtain ⟨_,_,req⟩ := s.required inf
    cases req
  | enter _ ih => exact ih s.enter inf
  | again _ ih => exact ih s.again inf
  | test _ ih =>
    obtain ⟨_,_,req⟩ := s.required inf
    cases req with
    | test bit _ => exact ih _ bit (s.test bit) inf
  | call permit _ ih =>
    rcases inf.more with (quiet | ⟨_,_,req,external,never⟩) | ⟨_,_,step,more⟩
    · exact s.finite quiet
    · cases s.current req
      exact bounded _ (permit.2 external) _ _ _ never
    · cases step with
      | enter req own =>
        cases s.current req
        exact permit.1 own supply busy bounded _ _ _ more
      | call req _ =>
        cases s.target req
        exact ih _ (by simp [Permits]) (s.call (by simp [Permits,answer])) more
      | item req out =>
        cases s.target req
        exact ih _ (by simp [Permits]) (s.call (by simp [Permits,itemName out])) more
      | release req =>
        cases s.target req
        exact ih _ (by simp [Permits,Exchange.release]) (s.call (by simp [Permits,Exchange.release])) more
      | text req _ =>
        cases s.target req
        exact ih _ (by simp [Permits]) (s.call (by simp [Permits,Exchange.textEq])) more

theorem settled (authored : p.plan n = some body)
    (stable : ∀ args, Visits (AllowsCall p safe) none ⟨args,[]⟩ body) : Settled p safe n := by
  intro σ supply busy bounded args m h
  apply (stable args).stops _ bounded
  constructor
  · simp [Legal,Focus.start]
  · intro worker present history
    cases Option.some.inj (present.symm.trans authored)
    exact (stable args).search
  · rintro _ _ ⟨_,found,requested⟩
    cases Option.some.inj (found.symm.trans authored)
    exact requested

/-- With arbitrary opaque suppliers the only possible divergence is
    a reached external procedure whose own execution diverges. -/
theorem Settled.external (stable : Settled p safe name) :
    Diverges p supply busy (Focus.start name args m h) ↔
      ∃ events f, Walk (Move p supply) (Focus.start name args m h) events f ∧ Outside p busy f := by
  have stop := stable supply (fun _ _ _ _ => False) (by simp) args m h
  constructor
  · rintro (inf | ⟨events,f,path,silent | child⟩)
    · exact (stop (.inl inf)).elim
    · exact (stop (.inr ⟨events,f,path,.inl silent⟩)).elim
    · exact ⟨events,f,path,child⟩
  · rintro ⟨events,f,path,child⟩
    exact .inr ⟨events,f,path,.inr child⟩

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination
