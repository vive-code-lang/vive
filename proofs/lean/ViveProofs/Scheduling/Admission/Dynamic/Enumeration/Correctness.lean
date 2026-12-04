-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Enumeration.Results
import ViveProofs.Scheduling.Admission.Dynamic.Correctness

namespace ViveProofs.Scheduling.Admission.Dynamic.Enumeration
open Vive.Core Reference

open Vive.Runtime.Service (RunOptions)
open Vive.Compiler.Correspondence.Lexical (Packet resolveFiles resolveText emitted resultWidth)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned returned)
open ViveProofs.Expressions
open Interleaving
variable {α : Type} [Origin α] {src : Result α} {d : Hosted.Driver σ}
open Vive.Compiler.Correspondence.Lexical.Borrowed (Program)
open Dynamic.History (Supplied pack votes)

open Vive.Compiler.Correspondence.Scheduling (driven Diverges)

def Holds (post : Property) (rows : Rows Output) :=
  ∀ v n, (v,n) ∈ rows.map Prod.snd → post v n

/-- Finite evidence for a postcondition, computed solely
    from the authored lexical program and initial state. -/
def CompleteWith (src : Result α) (name : String) (pol : RunPolicy) (xs : Actuals) (m : Memory) (post : Property) :=
  ∃ fuel rows, collect src name pol xs m fuel = some rows ∧ Holds post rows

theorem correct_iff : CompleteWith src name pol xs m post ↔ Correct src name pol xs m post := by
  constructor
  · rintro ⟨_,_,found,hs⟩
    exact ⟨fun v n out => hs v n ((outcomes found).mpr out),all found⟩
  · rintro ⟨post_,all_⟩
    obtain ⟨fuel,rows,hs⟩ := complete_iff.mpr all_
    exact ⟨fuel,rows,hs,fun _ _ mem => post_ _ _ ((outcomes hs).mp mem)⟩

variable (c : Certificate src compiled name target nominal) (fit : aligned c.proc xs) (ok : c.assumptions xs m)
include c fit ok

/-- An exhaustive source table satisfying a postcondition
    exists iff all physical policies are totally correct. -/
theorem total_iff : CompleteWith src name pol xs m post ↔ c.TotalOn d cfg pol h xs m post :=
  correct_iff.trans (c.total_iff fit ok)

/-- Failure of every source budget admits one truly infinite
    physical execution. The argument uses the finite branching
    of admissions to obtain a single infinite choice stream. -/
theorem diverges_iff : ¬Complete src name pol xs m ↔
    ∃ vote, Diverges (driven d c.graph cfg pol vote) (c.engine d cfg pol h xs m).begin_ := by
  rw [complete_iff,←c.possible_iff fit ok]
  constructor
  · intro no
    apply Classical.byContradiction
    intro none
    apply no
    intro bits
    apply Classical.byContradiction
    exact fun no_ => none ⟨bits,(c.divergent fit ok).mpr no_⟩
  · exact fun ⟨bits,h⟩ every => (c.divergent fit ok).mp h (every bits)

theorem stock (no : ¬Complete src name pol xs m) :
    ∃ voter : Bits, Copies.Stream d c.graph cfg pol (timed voter) (c.engine d cfg pol h xs m).begin_ := by
  have any_ := (diverges_iff (d := d) (cfg := cfg) (h := h) c fit ok).mp no
  obtain ⟨_,bad⟩ := (c.possible_iff fit ok).mpr any_
  exact c.stock fit ok bad

end ViveProofs.Scheduling.Admission.Dynamic.Enumeration
