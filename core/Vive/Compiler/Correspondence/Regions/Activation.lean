-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Regions.Stack

/-! In a procedure's local execution, one transition can stand for
    an entire internal call. Induction on the length of the original
    execution justifies recursive contracts, including mutual recursion.
    The host state may record the full sequence of provider effects. -/
namespace Vive.Compiler.Correspondence.Region.Reference
open Vive.Core Vive.Core.Reference Vive.Core.Reference.Machine

abbrev Contract (σ : Type) := Frame → Memory → σ → Stop → Memory → σ → Prop

variable {σ : Type} {p : Checked} {policy : RunPolicy} {oracle : Provider.Oracle σ}
  {calls : Contract σ}

/-- Collapse an internal call into the return to its saved continuation,
    or a fault that releases the saved frame. Preflight refusals and
    provider dispatches still take an ordinary single transition. -/
inductive Local (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (calls : Contract σ) :
    Region Empty (State σ) (State σ) where
  | direct (s : Provider.Step p policy oracle f [] m a y b) (d : depth y = 0) :
      Local p policy oracle calls (.next f [] m,a) [] (y,b)
  | call (s : Provider.Step p policy oracle f [] m a (.next g [k] mid) b)
      (ran : calls g mid b answer out c) :
      Local p policy oracle calls (.next f [] m,a) [] (stacked [k] (.stop answer out),c)

def activation (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (calls : Contract σ) :
    Region.Machine Empty (State σ) := ⟨Local p policy oracle calls,ended⟩

def Activated (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (calls : Contract σ) : Contract σ :=
  fun f mem host answer out last =>
    ∃ n, Walk (Local p policy oracle calls) n (.next f [] mem,host) [] (.stop answer out,last)

def actual (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) : Contract σ :=
  fun f => Provider.Execution p policy oracle f []

abbrev entails (a b : Contract σ) :=
  ∀ {f m h r out last}, a f m h r out last → b f m h r out last

theorem Local.expanded (sound : entails calls (actual p policy oracle)) (h : Local p policy oracle calls x trace y) :
    ∃ n, Walk (step p policy oracle) (n+1) x trace y := by
  cases h with
  | direct s _ => exact ⟨0,Walk.cons (left := []) ⟨rfl,s⟩ .nil⟩
  | call s ran =>
    obtain ⟨n,w⟩ := of_execution (sound ran)
    exact ⟨n,Walk.cons (left := []) ⟨rfl,s⟩ (walk_stack w)⟩

theorem expanded (sound : entails calls (actual p policy oracle))
    (h : Walk (Local p policy oracle calls) n x trace y) :
    ∃ l, n ≤ l ∧ Walk (step p policy oracle) l x trace y := by
  induction h with
  | nil => exact ⟨0,Nat.le_refl _,.nil⟩
  | cons first _ ih =>
    obtain ⟨a,pref⟩ := first.expanded sound
    obtain ⟨b,k,suff⟩ := ih
    exact ⟨a+1+b,by omega,pref.append suff⟩

theorem Activated.actual (sound : entails calls (actual p policy oracle)) :
    entails (Activated p policy oracle calls) (actual p policy oracle) := by
  rintro f m a r out b ⟨_,w⟩
  obtain ⟨_,_,path⟩ := expanded sound w
  exact execution path

private theorem resume_depth : depth (stacked [k] (.stop answer out)) = 0 := by cases answer <;> rfl

/-- The cost of each complete inner call is strictly smaller than the
    cost of the path containing its dispatch instruction. -/
theorem summarize (w : Walk (step p policy oracle) n x events z) (base : depth x.1 = 0) (done : ended z)
    (calls_ok : ∀ {l g mem host answer out last}, l < n →
      Walk (step p policy oracle) l (.next g [] mem,host) [] (.stop answer out,last) →
      calls g mem host answer out last) :
    ∃ l, Walk (Local p policy oracle calls) l x events z := by
  induction n using Nat.strongRecOn generalizing x events with
  | ind n ih =>
    cases w with
    | nil => exact ⟨0,.nil⟩
    | @cons _ _ y _ _ _ s rest =>
      rcases x with ⟨_ | ⟨f,ks,m⟩,a⟩
      · cases s
      have empty_ : ks = [] := List.length_eq_zero_iff.mp base
      subst ks
      rcases y with ⟨y,b⟩
      obtain ⟨rfl,raw⟩ := s
      by_cases low : depth y = 0
      · obtain ⟨k,path⟩ := ih _ (by omega) rest low (fun h w => calls_ok (by omega) w)
        exact ⟨k+1,Walk.cons (.direct raw low) path⟩
      have bound := push_at_most_one raw
      cases y with
      | stop _ _ => exact (low rfl).elim
      | next g ks mid =>
        rcases ks with _ | ⟨k,tail⟩
        · exact (low rfl).elim
        have eq : tail = [] := by simpa [depth] using bound
        subst tail
        obtain ⟨c,⟨q,h⟩,t,final,inner,suffix,cost⟩ := walk_unstack (.next g [] mid,b) [k] rest done
        cases q with
        | next _ _ _ => cases final
        | stop answer out =>
          have called := calls_ok (by omega) inner
          obtain ⟨l,path⟩ := ih _ (by omega) suffix resume_depth (fun ht w => calls_ok (by omega) w)
          exact ⟨l+1,Walk.cons (.call raw called) path⟩

theorem actual_activated : entails (actual p policy oracle) (Activated p policy oracle (actual p policy oracle)) := by
  intro f m a r out b h
  obtain ⟨n,w⟩ := of_execution h
  exact summarize w rfl True.intro (fun _ w => execution w)

/-- To prove an arbitrary contract of every completed execution it
    suffices to prove it for one activation, assuming it for callees. -/
theorem induction_on_calls (body : entails (Activated p policy oracle calls) calls) :
    entails (actual p policy oracle) calls := by
  intro f m a r out b h
  obtain ⟨n,w⟩ := of_execution h
  clear h
  induction n using Nat.strongRecOn generalizing f m a r out b with
  | ind n ih => exact body (summarize w rfl True.intro fun lt call => ih _ lt call)

end Vive.Compiler.Correspondence.Region.Reference
