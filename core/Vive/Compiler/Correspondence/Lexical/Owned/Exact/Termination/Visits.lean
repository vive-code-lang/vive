-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination.Suffix
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Program

/-!
# Strong normalization within a source invocation

A visit follows every response satisfying the chosen reply
law, with a proof for the named callee. The trivial law
permits arbitrary partial suppliers. Stronger laws can use
the relation between a request's actual arguments and the
public slots in its reply.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination

open Core Reference Marked Paths
open Vive.Analysis (Infinite)

open Owned.Results (Permits)

abbrev Law := String → Slots → Bool → Slots → Prop

def anyReply : Law := fun _ _ _ _ => True

structure Rules where
  names : String → Prop
  sigs : Contracts
  law : Law

def Rules.reply (r : Rules) (env : Tape) (t : Target) (bs : List Binding) (e : Exchange) :=
  match t with
  | .procedure n => r.law n ((inputs r.sigs t bs).values env) e.ok e.returned
  | _ => True

def AcceptsName (permit : String → Prop) : Target → Prop
  | .procedure n => permit n
  | _ => True

inductive Visits (permit : Rules) : Option Protocol → Tape → Protocol → Prop where
  | free : Visits permit loop env .free
  | unsupported : Visits permit loop env (.unsupported why)
  | returns : Visits permit loop env (.returns bit bs)
  | call (allowed : AcceptsName permit.names t)
      (more : ∀ (r : Exchange), Permits t r.ok → permit.reply env t xs r → Visits permit loop (Exact.received env r) (k r.ok)) :
      Visits permit loop env (.call t xs k)
  | test {t : Test} (more : ∀ b, t.value env = some b → Visits permit loop env (k b)) :
      Visits permit loop env (.test t k)
  | enter (more : Visits permit (some (round xs k)) ⟨capture env xs.values,[]⟩ (round xs k)) :
      Visits permit loop env (.enter xs k)
  | again (more : Visits permit (some body) ⟨capture env (nextBindings bs),[]⟩ body) :
      Visits permit (some body) env (.again bs)

def Answers (p : Program) (supply : Supply σ) (law : Law) :=
  ∀ {n args m h bit out b k tree}, ProducesTree p supply n args m h bit out b k tree → law n args bit out

def FiniteUsing (p : Program) (safe : String → Prop) (law : Law) (name : String) :=
  ∀ {σ} (supply : Supply σ) (busy : Unbounded σ), Answers p supply law → (∀ n, safe n → ∀ xs m h, ¬ busy n xs m h) →
    ∀ args m h, ¬ Diverges p supply busy (Focus.start name args m h)

/-- A normalized invocation cannot diverge under arbitrary partial
    supplies, provided the named opaque procedures do not diverge. -/
def Settled (p : Program) (safe : String → Prop) (name : String) :=
  ∀ {σ} (supply : Supply σ) (busy : Unbounded σ), (∀ n, safe n → ∀ xs m h, ¬ busy n xs m h) →
    ∀ args m h, ¬ Diverges p supply busy (Focus.start name args m h)

theorem FiniteUsing.settled (h : FiniteUsing p safe anyReply name) : Settled p safe name :=
  fun supply busy => h supply busy (fun _ => True.intro)

def AllowsCall (p : Program) (safe : String → Prop) (law : Law) (name : String) :=
  ((p.definition name).isSome → FiniteUsing p safe law name) ∧ (p.definition name = none → safe name)

def rules (p : Program) (safe : String → Prop) (law : Law) : Rules := ⟨AllowsCall p safe law,p.contracts,law⟩

variable {p : Program}

theorem Visits.stops (ok : Visits (rules p safe law) loop env plan) (s : Suffix p f loop env plan)
    (approved : Answers p supply law) (bounded : ∀ n, safe n → ∀ xs m h, ¬ busy n xs m h) : ¬ Diverges p supply busy f := by
  intro inf
  induction ok generalizing f with
  | free | unsupported | returns =>
    rcases s.required inf with forever | ⟨_,_,req⟩
    · obtain ⟨_,step,_⟩ := forever.tail
      cases step
    · cases req
  | enter _ ih => exact ih s.enter inf
  | again _ ih => exact ih s.again inf
  | test _ ih =>
    rcases s.required inf with forever | ⟨_,_,req⟩
    · obtain ⟨_,step,_⟩ := forever.tail
      cases step with
      | test bit => exact ih _ bit (s.test bit) inf
    · cases req with
      | test bit _ => exact ih _ bit (s.test bit) inf
  | call permit _ ih =>
    rcases inf.more with (quiet | ⟨_,_,req,external,never⟩) | ⟨_,_,step,more⟩
    · obtain ⟨_,step,_⟩ := (s.search quiet).tail
      cases step
    · cases s.current req
      exact bounded _ (permit.2 external) _ _ _ never
    · cases step with
      | enter req own =>
        cases s.current req
        exact permit.1 own supply busy approved bounded _ _ _ more
      | call req ran =>
        cases s.current req
        refine ih _ (by simp [Permits]) ?_ s.call more
        exact approved ran
      | item req _ | text req _ =>
        cases s.target req
        exact ih _ (by simp [Permits]) True.intro s.call more
      | release req =>
        cases s.target req
        exact ih _ (by simp [Permits,Exchange.release]) True.intro s.call more

theorem finiteUsing (authored : p.plan n = some body)
    (stable : ∀ args, Visits (rules p safe law) none ⟨args,[]⟩ body) : FiniteUsing p safe law n :=
  fun _ _ approved bounded args _ _ => (stable args).stops (.start authored) approved bounded

theorem external_iff (stop : ¬ Diverges p supply (fun _ _ _ _ => False) start) :
    Diverges p supply busy start ↔ ∃ events f, Walk (Move p supply) start events f ∧ Outside p busy f := by
  constructor
  · rintro (inf | ⟨events,f,path,silent | child⟩)
    · exact (stop (.inl inf)).elim
    · exact (stop (.inr ⟨events,f,path,.inl silent⟩)).elim
    · exact ⟨events,f,path,child⟩
  · rintro ⟨events,f,path,child⟩
    exact .inr ⟨events,f,path,.inr child⟩

/-- With arbitrary opaque suppliers the only possible divergence is
    a reached external procedure whose own execution diverges. -/
theorem Settled.external (stable : Settled p safe name) :
    Diverges p supply busy (Focus.start name args m h) ↔
      ∃ events f, Walk (Move p supply) (Focus.start name args m h) events f ∧ Outside p busy f := by
  exact external_iff (stable supply (fun _ _ _ _ => False) (by simp) args m h)

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination
