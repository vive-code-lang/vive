-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination.Visits

/-!
# One visit between restorations of lexical bindings

An individual phase can transfer to a later piece or restore
its own header. In the latter case, a rank over the carried
slot values decreases strictly. Well-founded induction gives
normalization for any number of such restorations.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination

open Core Reference Marked Paths
open Vive.Analysis (Infinite)

open Owned.Results (Permits)

abbrev Back := Slots → Slots → Prop
abbrev Uniform (permit : Rules) (plan : Protocol) := ∀ slots, Visits permit (some plan) ⟨slots,[]⟩ plan

inductive Phase (permit : Rules) (back : Back) : Tape → Protocol → Prop where
  | free : Phase permit back env .free
  | unsupported : Phase permit back env (.unsupported why)
  | returns : Phase permit back env (.returns bit bs)
  | call (allowed : AcceptsName permit.names t)
      (more : ∀ (r : Exchange), Permits t r.ok → permit.reply env t xs r → Phase permit back (Exact.received env r) (k r.ok)) :
      Phase permit back env (.call t xs k)
  | test {t : Test} (more : ∀ b, t.value env = some b → Phase permit back env (k b)) :
      Phase permit back env (.test t k)
  | enter (more : Visits permit (some (round xs k)) ⟨capture env xs.values,[]⟩ (round xs k)) :
      Phase permit back env (.enter xs k)
  | again (more : back env.initial (capture env (nextBindings bs))) : Phase permit back env (.again bs)

theorem Phase.visits (phase : Phase permit back env plan)
    (resume : ∀ s, back env.initial s → ∃ run, loop = some run ∧ Visits permit loop ⟨s,[]⟩ run) :
    Visits permit loop env plan := by
  induction phase with
  | free => exact .free
  | unsupported => exact .unsupported
  | returns => exact .returns
  | enter ready => exact .enter ready
  | call child _ ih => exact .call child (fun r legal approved => ih r legal approved resume)
  | test _ ih => exact .test (fun bit found => ih bit found resume)
  | again transfer =>
    obtain ⟨run,rfl,more⟩ := resume _ transfer
    exact .again more

def never : Back := fun _ _ => False

theorem Phase.done (phase : Phase permit never env plan) : Visits permit loop env plan :=
  phase.visits (fun _ impossible => False.elim impossible)

def decreases (rank : Slots → Nat) : Back := fun before after_ => rank after_ < rank before

theorem recurs {rank : Slots → Nat} (valid : ∀ s, Phase permit (decreases rank) ⟨s,[]⟩ body) (s : Slots) :
    Visits permit (some body) ⟨s,[]⟩ body := by
  apply (valid s).visits
  intro slots less
  exact ⟨_,rfl,recurs valid slots⟩
termination_by rank s

theorem Phase.join (phase : Phase permit back env plan) (later : Uniform permit tail) :
    Visits permit loop env (Joins.follow width tail plan) := by
  induction phase with
  | free => exact .free
  | unsupported | enter => exact .unsupported
  | returns => exact .returns
  | call child _ ih => exact .call child ih
  | test _ ih => exact .test ih
  | again => exact .enter (later _)

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination
