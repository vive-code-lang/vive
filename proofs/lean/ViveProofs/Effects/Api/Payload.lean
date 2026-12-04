-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.Interface
import Vive.Core.Result
import ViveProofs.Json.Object

namespace ViveProofs.Effects.Api
open Vive.Surface
open Vive.Core.Result (bind_ok)
open Driver (Interface json apiFingerprint)
open ViveProofs.Json (Object field?)

abbrev functionObject (i : Interface) (fs) := json (i.definitions fs).1.toList

def HasRows (i : Interface) (fs : Array (String × CheckedFunction)) (doc : Lean.Json) :=
  Object doc ∧ field? doc "functions" = some (functionObject i fs)

private theorem prepend {xs : Json.Fields} (has : xs.reverse.lookup k = some v) :
    (e :: xs).reverse.lookup k = some v := by simp [List.lookup_append,has]

private theorem optional {xs : Json.Fields} (c : Prop) [Decidable c] (has : xs.reverse.lookup k = some v) :
    (if c then xs else e :: xs).reverse.lookup k = some v := by split <;> first | exact has | exact prepend has

private theorem contents {i : Interface} (ok : i.contract entry = .ok doc) :
    ∃ fs schemes, i.selectApi entry = .ok (fs,schemes) ∧ HasRows i fs doc := by
  unfold Interface.contract at ok
  obtain ⟨⟨fs,ss⟩,select,ok⟩ := bind_ok ok
  refine ⟨fs,ss,select,?_⟩
  unfold Interface.describeApi at ok
  dsimp only at ok
  cases split_ : i.definitions fs with | mk defs native =>
    rw [split_] at ok
    dsimp only at ok
    unfold HasRows functionObject
    rw [split_]
    obtain ⟨_,_,eq⟩ := bind_ok ok
    cases Except.ok.inj eq
    refine ⟨Json.object _,?_⟩
    simp only [json,Json.get]
    repeat' first | apply optional | rfl | apply prepend

/-- The function object is the same in the returned API and in
    the semantic contract used to compute its fingerprint. -/
structure Output (i : Interface) (entry : Option String) (fs : Array (String × CheckedFunction))
    (doc result : Lean.Json) : Prop where
  selection : ∃ schemes, i.selectApi entry = .ok (fs,schemes)
  contract : i.contract entry = .ok doc
  before : HasRows i fs doc
  after : HasRows i fs result
  fingerprint : field? result "fingerprint" = some (.str (apiFingerprint doc))

theorem output {i : Interface} (run : i.api entry = .ok result) : ∃ fs doc, Output i entry fs doc result := by
  unfold Interface.api at run
  obtain ⟨doc,read,done_⟩ := bind_ok run
  obtain ⟨fs,schemes,select,before⟩ := contents read
  cases Except.ok.inj done_
  refine ⟨fs,doc,⟨schemes,select⟩,read,before,⟨before.1.set _ _,?_⟩,?_⟩
  · rw [Json.get_set before.1,if_neg (by decide)]
    exact before.2
  · simp only [Json.get_set before.1,↓reduceIte]

end ViveProofs.Effects.Api
