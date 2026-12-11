-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Scope

/-!
# Finite representatives for the observations of a service

Each representative pairs a real launch configuration with its result.
The visited profiles cover all configurations in the given domain.
The accumulator lets the search continue on the path of an accepted
allocation after finishing the path that denies it.
-/
namespace Vive.Compiler.Service.Launch
open Runtime.Service (RunOptions)
open Domain (Refines)

abbrev Sample (α : Type) := RunOptions × α

structure Profiles (s : Domain) (f : RunOptions → α) (prior : List (Sample α)) where
  values : List (Sample α)
  kept : ∀ x ∈ prior, x ∈ values
  actual : ∀ x ∈ values, x ∈ prior ∨ f x.1 = x.2
  covers : ∀ cfg, s.has cfg → ∃ x ∈ values, f cfg = x.2

abbrev Build (s : Domain) (f : RunOptions → α) := ∀ prior, Profiles s f prior
abbrev Fixed (s : Domain) (f : RunOptions → α) (value : α) := ∀ cfg, s.has cfg → f cfg = value

abbrev Accept (domain : Domain) (input : RunOptions → α) (F : Domain → Type) :=
  ∀ s x, Refines s domain → Fixed s input x → F s

abbrev Continue (domain : Domain) (input : RunOptions → α) (goal : RunOptions → β) :=
  Accept domain input (fun s => Build s goal)

variable {s : Domain} {f : RunOptions → α}

def Profiles.single (s : Domain) (answer : α) (ok : Fixed s f answer) : Build s f := fun prior =>
  ⟨(s.value,answer)::prior,fun _ hit => .tail _ hit,by
    intro _ hit
    rcases List.mem_cons.mp hit with rfl | h
    · exact .inr (ok _ s.contains)
    · exact .inl h,
   fun c h => ⟨_,.head _,ok c h⟩⟩

theorem Profiles.sampled (cases : Profiles {} f []) (mem : x ∈ cases.values) : f x.1 = x.2 :=
  (cases.actual x mem).resolve_left (by simp)

theorem Profiles.complete (cases : Profiles {} f []) (cfg : RunOptions) : ∃ x ∈ cases.values, f cfg = x.2 :=
  cases.covers cfg (Domain.initially cfg)

/-- Project a joint observation without changing its representative launches. -/
def Profiles.map (runs : Profiles {} f []) (g : α → β) : Profiles {} (fun cfg => g (f cfg)) [] where
  values := runs.values.map (Prod.map id g)
  kept _ h := (List.not_mem_nil h).elim
  actual _ h := by
    obtain ⟨row,mem,rfl⟩ := List.mem_map.mp h
    exact .inr (congrArg g (runs.sampled mem))
  covers cfg _ := by
    obtain ⟨row,mem,eq⟩ := runs.complete cfg
    exact ⟨_,List.mem_map.mpr ⟨row,mem,rfl⟩,congrArg g eq⟩

private theorem picked (unset : s.fixedAt k = false) : Refines (s.pick k b) s ∧ (s.pick k b).uniform k := by
  have transfer (c) := (Domain.choice s (c := c) unset b).mp
  exact ⟨fun c h => (transfer c h).1,fun c d h g _ => (transfer c h).2.trans (transfer d g).2.symm⟩

def Profiles.combine (unset : s.known k = false) (yes : Profiles (s.pick k true) f prior)
    (no : Profiles (s.pick k false) f yes.values) : Profiles s f prior where
  values := no.values
  kept x h := no.kept x (yes.kept x h)
  actual x h := (no.actual x h).elim (yes.actual x) Or.inr
  covers cfg h := by
    have input : (s.pick k (k.read cfg)).has cfg := (Domain.split s unset _).mpr ⟨h,rfl⟩
    cases test : k.read cfg <;> rw [test] at input
    · exact no.covers cfg input
    · obtain ⟨x,hx,eq⟩ := yes.covers cfg input
      exact ⟨x,no.kept x hx,eq⟩

/-- Combine two inhabited subdomains when a launch decision is open.
    The consumer chooses whether to collect rows or check a proposition. -/
abbrev Split (F : Domain → Type) :=
  ∀ (s : Domain) (k : Test), s.fixedAt k = false → (∀ b, F (s.pick k b)) → F s

@[macro_inline] private def ask (both : Split F) (s : Domain) (k : Test)
    (done : ∀ t, Refines t s → t.uniform k → F t) : F s :=
  if h : s.fixedAt k = false then
    both s k h fun b => done (s.pick k b) (picked h).1 (picked h).2
  else done s (fun _ x => x) (Domain.resolved (by simpa using h))

abbrev Ready (s : Domain) (tests : List Test) := ∀ k ∈ tests, s.uniform k

theorem Domain.ready (known : tests.all s.fixedAt) : Ready s tests :=
  fun k hit => Domain.resolved (List.all_eq_true.mp known k hit)

@[specialize] private def partition (both : Split F) (s : Domain) (tests : List Test)
    (done : ∀ t, Refines t s → Ready t tests → F t) : F s :=
  match tests with
  | [] => done s (fun _ x => x) (by simp [Ready])
  | k :: ks => ask both s k fun r sub head =>
    partition both r ks fun t small rest =>
      done t (fun c m => sub c (small c m)) (by
        intro i mem
        rcases List.mem_cons.mp mem with rfl | hi
        · exact head.sub small
        · exact rest i hi)

/-- Continue in the current domain when every field is known. This is
the path taken on successive iterations of a deterministic loop. -/
@[macro_inline] def divide (both : Split F) (s : Domain) (tests : List Test)
    (done : ∀ t, Refines t s → Ready t tests → F t) : F s :=
  if known : tests.all s.fixedAt then
    done s (fun _ x => x) (Domain.ready known)
  else partition both s tests done

@[inline] def Profiles.collect : Split (fun t => Build t f) := fun _ _ unset visit prior =>
  let yes := visit true prior
  Profiles.combine (Domain.unresolved unset) yes (visit false yes.values)

@[macro_inline] def resolve (s : Domain) (tests : List Test)
    (done : ∀ t, Refines t s → Ready t tests → Build t f) : Build s f :=
  divide Profiles.collect s tests done

end Vive.Compiler.Service.Launch
