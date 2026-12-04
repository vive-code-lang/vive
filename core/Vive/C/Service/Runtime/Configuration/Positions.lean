-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Configuration.Source

/-!
# Successful traversal of the physical argv positions

Each transition records its exact argument indices and the bound
on the following loop index. Denial consumes positions i, i+1 and
i+2 before i advances by three. These bounds also keep the signed
index transitions representable when argc fits the C int.
-/
namespace Vive.C.Service.Runtime.Configuration

open Vive.Runtime.Service (RunOptions)

inductive Visit (k : Kernel) (argv : List String) : Nat → State → State → Prop where
  | done : Visit k argv argv.length s s
  | one (bound : i+1 ≤ argv.length) (arg : argv[i]? = some name)
      (rule : k.flags.lookup name = some assignment)
      (more : Visit k argv (i+1) (s.put assignment) z) : Visit k argv i s z
  | key (bound : i+3 ≤ argv.length) (arg : argv[i]? = some k.denial)
      (no : k.flags.lookup k.denial = none) (fresh : s.denyIdentity = false)
      (a : argv[i+1]? = some bank) (b : argv[i+2]? = some epoch)
      (x : k.decimal.parse bank = some first) (y : k.decimal.parse epoch = some last)
      (more : Visit k argv (i+3) (s.deny first last) z) : Visit k argv i s z

private theorem assigned {k : Kernel} (used : k.flags.lookup name = some value_) :
    k.loop s (name::rest) = k.loop (s.put value_) rest := by
  cases rest with
  | nil => simp [Kernel.loop,used]
  | cons a tail => cases tail <;> simp [Kernel.loop,used]

theorem positions {k : Kernel} (old : List String) (flags : List String) (ok : k.loop s flags = some z) :
    Visit k (old ++ flags) old.length s z := by
  cases flags with
  | nil => cases Option.some.inj ok; simpa using (Visit.done (k := k) (argv := old) (s := s))
  | cons name rest =>
    cases rule : k.flags.lookup name with
    | some a =>
      rw [assigned rule] at ok
      have next := positions (old++[name]) rest ok
      exact .one (by simp) (by simp) rule (by simpa using next)
    | none =>
      cases rest with
      | nil => simp [Kernel.loop,rule] at ok
      | cons bank more =>
        cases more with
        | nil => simp [Kernel.loop,rule] at ok
        | cons epoch rest =>
          simp only [Kernel.loop,rule] at ok
          split at ok <;> try contradiction
          rename_i accepts
          have pair : name = k.denial ∧ s.denyIdentity = false := by simpa using accepts
          obtain ⟨rfl,fresh⟩ := pair
          obtain ⟨x,b,ok⟩ := Option.bind_eq_some.mp ok
          obtain ⟨y,e,ok⟩ := Option.bind_eq_some.mp ok
          have next := positions (old++[k.denial,bank,epoch]) rest ok
          have at1 : old.length+1-old.length = 1 := by omega
          have at2 : old.length+2-old.length = 2 := by omega
          exact .key (by simp) (by simp) rule fresh (by simp [at1]) (by simp [at2]) b e (by simpa using next)
termination_by flags.length

private theorem at_position {argv : List String} (hit : argv[i]? = some a) :
    argv.drop i = a :: argv.drop (i+1) := by
  obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  exact List.drop_eq_getElem_cons bound

theorem Visit.interpreted (path : Visit k argv i s z) : k.loop s (argv.drop i) = some z := by
  induction path with
  | done => simp [Kernel.loop]
  | one _ arg r _ ih => rw [at_position arg,assigned r]; exact ih
  | key _ arg no fresh a b x y _ ih =>
    rw [at_position arg,at_position a,at_position b]
    simpa [Kernel.loop,no,fresh,x,y] using ih

theorem Certificate.indexed (cert : Certificate src mode) :
    process src mode prior flags = some z ↔
      Visit Kernel.standard (argv0::flags) 1 (Kernel.standard.reset prior) z := by
  simp only [process,cert.program]
  constructor
  · exact positions [argv0] flags
  · exact Visit.interpreted

end Vive.C.Service.Runtime.Configuration
