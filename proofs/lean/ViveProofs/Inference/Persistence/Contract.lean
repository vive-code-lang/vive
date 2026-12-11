-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Headers
import ViveProofs.Inference.Persistence.Queries
import ViveProofs.Inference.Headers.Legal

/-! A private signature can enter ordinary body checking when its
    result is known. Omitted private views need an ordinary resource
    finalizer. If the result itself is inferred, it and the inputs
    passed by value must have known copyable types. -/

namespace ViveProofs.Inference.Persistence

open Vive.Surface Vive.Surface.Elaboration
open Unification

open ViveProofs.Parser (Reads)
open Ownership.Signatures
open Traversal (sequence pairs)

abbrev InputSlot := Token × Var × ParamMode

def InferredResult (env : TypeEnv) (d : Decl) (fn : FunctionDecl) :=
  fn.result = none ∧ env.signatures[d.name.text]? = none

def ViewPositions (w : Work) (sig : Signature) (f : Facts) :=
  Discovery.ViewHeader w.decl w.function → ∀ item ∈ w.function.params.toList.zip sig.params.toList,
    item.1.type = none → item.1.mode = .view → ∃ t, f.type item.2.2.1 = some t ∧ Discovery.Retained f.env t

def ValueResult (env : TypeEnv) (d : Decl) (t : Ty) :=
  Discovery.Copyable env t ∧ ∀ tag ∈ env.alternatives t, tag.1 ≠ d.name.text

def ValuePositions (w : Work) (sig : Signature) (f : Facts) (t : Ty) :=
  InferredResult f.env w.decl w.function → ValueResult f.env w.decl t ∧
    ∀ item ∈ w.function.params.toList.zip sig.params.toList,
      item.1.mode = .value → ∃ ty, f.type item.2.2.1 = some ty ∧ Discovery.Copyable f.env ty

def Entry (w : Work) (sig : Signature) (f : Facts) (t : Ty) :=
  f.type sig.result = some t ∧ ViewPositions w sig f ∧ ValuePositions w sig f t

private def viewInput (env : TypeEnv) (p : ParamDecl) (input : InputSlot) : Solve Unit := do
  if p.type.isNone && p.mode == .view then
    let t ← known p.name.toSite input.2.1 "unresolved private resource view; add an annotation"
    unless inferredViewResource env t do
      atSite p.name.toSite "S_RESOURCE" "inferred view inputs require an ordinary finalized resource"

private def visitInputs (check : ParamDecl → InputSlot → Solve Unit) (ps : Array ParamDecl) (fs : Array InputSlot) : Solve Unit := do
  for p in ps, input in fs do check p input

private theorem visit_pairs (check : ParamDecl → InputSlot → Solve Unit) (ps : Array ParamDecl) (fs : Array InputSlot) :
    visitInputs check ps fs = pairs check ps fs := by
  unfold visitInputs pairs
  dsimp only
  congr 2
  funext a s
  cases h : Stream.next? s with
  | none => rfl
  | some p => rcases p with ⟨_, _⟩; rfl

private def views (w : Work) (sig : Signature) : Solve Unit := do
  let q ← get
  if privateViewInference w.decl w.function then visitInputs (viewInput q.env) w.function.params sig.params

private def value (t : Ty) (site : Site) (msg : String) : Solve Unit := do
  unless inferredValue (← get).env t do atSite site "S_UNSUPPORTED" msg

private def valueInput (p : ParamDecl) (input : InputSlot) : Solve Unit := do
  if p.mode == .value then
    let t ← known p.name.toSite input.2.1 "unresolved private parameter contract; add an annotation"
    value t p.name.toSite "an inferred result requires copyable value inputs"

private def resultName (w : Work) (t : Ty) : Solve Unit := do
  liftM <| w.checkResultName (← get).env w.path t

private def values (w : Work) (sig : Signature) (t : Ty) : Solve Unit := do
  if w.function.result.isNone && !(← get).env.signatures.contains w.decl.name.text then
    value t w.decl.name.toSite "an inferred result must be a copyable value"
    resultName w t
    visitInputs valueInput w.function.params sig.params

private def output (w : Work) (sig : Signature) :=
  known w.decl.name.toSite sig.result "unresolved private result contract; add an annotation"

private theorem if_bind {p : Prop} [Decidable p] (a b : Solve α) (k : α → Solve β) :
    ((if p then a else b) >>= k) = if p then a >>= k else b >>= k := by split <;> rfl

private theorem parts (w : Work) (sig : Signature) :
    w.checkContract sig = (do
      let t ← output w sig
      views w sig
      values w sig t
      return t) := by
  simp only [Work.checkContract, output, views, visitInputs, viewInput, values, valueInput, value, resultName,
    bind_assoc, if_bind, pure_bind]
  rfl

private theorem view_test (env : TypeEnv) (p : ParamDecl) (input : InputSlot) :
    Tests (viewInput env p input) (fun f => p.type = none → p.mode = .view →
      ∃ t, f.type input.2.1 = some t ∧ Discovery.Retained env t) := by
  unfold viewInput
  refine (Tests.when _ (Decides.bind (u := fun _ ty _ => inferredViewResource env ty = true)
    (Decides.known ..) (fun ty => Tests.require ..))).congr ?_
  simp [Discovery.inferred_resource, beq_iff_eq, and_imp]

private theorem views_test (w : Work) (sig : Signature) : Tests (views w sig) (ViewPositions w sig) := by
  have all (env : TypeEnv) := Tests.series (act := fun item : ParamDecl × InputSlot => viewInput env item.1 item.2)
    (rule := fun item f => item.1.type = none → item.1.mode = .view →
      ∃ t, f.type item.2.2.1 = some t ∧ Discovery.Retained env t)
    (fun _ => view_test ..) (w.function.params.toList.zip sig.params.toList)
  simp only [← Traversal.pairs_sequence, ← visit_pairs] at all
  have needed (env) := Tests.when (privateViewInference w.decl w.function = true) (all env)
  exact (Decides.env needed).congr (by simp [ViewPositions, Discovery.private_header])

private theorem value_test (t : Ty) (site : Site) (msg : String) :
    Tests (value t site msg) (fun f => Discovery.Copyable f.env t) :=
  (Decides.env (fun env => Tests.require (inferredValue env t = true) site "S_UNSUPPORTED" msg)).congr
    (by simp [Discovery.inferred_value])

private theorem input_test (p : ParamDecl) (input : InputSlot) :
    Tests (valueInput p input) (fun f => p.mode = .value →
      ∃ ty, f.type input.2.1 = some ty ∧ Discovery.Copyable f.env ty) := by
  unfold valueInput
  exact (Tests.when _ (Decides.bind (u := fun f ty _ => Discovery.Copyable f.env ty)
    (Decides.known ..) (fun ty => value_test ty ..))).congr (by simp [beq_iff_eq])

private theorem fixed_test (op : Except String Unit) : Tests (liftM op) (fun _ => op = .ok ()) := by
  cases op with
  | error e => exact ⟨fun _ _ => ⟨(fun ⟨_,h⟩ => nomatch h), (fun h => nomatch h)⟩, fun h => nomatch h⟩
  | ok x => cases x; exact Tests.trivial.congr (by simp)

private theorem name_test (w : Work) (t : Ty) :
    Tests (resultName w t) (fun f => ∀ tag ∈ f.env.alternatives t, tag.1 ≠ w.decl.name.text) :=
  (Decides.env (fun env => fixed_test (w.checkResultName env w.path t))).congr
    (by simp [Headers.result_name])

private theorem values_test (w : Work) (sig : Signature) (t : Ty) : Tests (values w sig t) (fun f => ValuePositions w sig f t) := by
  have inputs := Tests.series (act := fun item : ParamDecl × InputSlot => valueInput item.1 item.2)
    (rule := fun item f => item.1.mode = .value → ∃ ty, f.type item.2.2.1 = some ty ∧ Discovery.Copyable f.env ty)
    (fun _ => input_test ..) (w.function.params.toList.zip sig.params.toList)
  simp only [← Traversal.pairs_sequence, ← visit_pairs] at inputs
  have result := value_test t w.decl.name.toSite "an inferred result must be a copyable value"
  have both := result.then ((name_test w t).then inputs)
  have needed (env : TypeEnv) := Tests.when ((w.function.result.isNone && !env.signatures.contains w.decl.name.text) = true) both
  exact (Decides.env needed).congr (by simp [ValuePositions, ValueResult, InferredResult, Std.HashMap.contains_eq_isSome_getElem?, and_assoc])

theorem entry_test (w : Work) (sig : Signature) : Decides (w.checkContract sig) (Entry w sig) := by
  rw [parts]
  have checks (t) := (views_test w sig).then (values_test w sig t)
  have returned (t) := Decides.bind (u := fun _ (_ : Unit) y => t = y) (checks t) (fun _ => Decides.pure t)
  have result : Decides (output w sig) (fun f t => f.type sig.result = some t) := Decides.known ..
  have test := Decides.bind (u := fun f t y => ∃ _ : Unit, (ViewPositions w sig f ∧ ValuePositions w sig f t) ∧ t = y)
    result returned
  simp only [bind_assoc] at test
  exact test.congr (by simp [Entry, ← and_assoc])

theorem checkContract_iff (w : Work) (sig : Signature) (q : Problem) (t : Ty) :
    (∃ z, Reads (w.checkContract sig) q t z) ↔ Entry w sig (facts q) t := (entry_test ..).answer q t

theorem Entry.grow {q z : Problem} (h : Entry w sig (facts q) t) (env : z.env = q.env)
    (retains : Retains q.store z.store) : Entry w sig (facts z) t := by
  have base : (facts z).env = (facts q).env := env
  refine ⟨retains.known h.1, ?_, ?_⟩
  · intro header pair mem omitted mode
    obtain ⟨ty, known_, ok⟩ := h.2.1 header pair mem omitted mode
    exact ⟨ty, retains.known known_, by rw [base]; exact ok⟩
  intro inferred
  obtain ⟨result, inputs⟩ := h.2.2 (base ▸ inferred)
  rw [base]
  exact ⟨result, fun p mem mode => let ⟨ty, found, ok⟩ := inputs p mem mode; ⟨ty, retains.known found, ok⟩⟩

/-- The view and value policies by parameter index, usable with a
    source model as well as the emitted parameter types. -/
def InputPolicy (env : TypeEnv) (d : Decl) (fn : FunctionDecl) (count : Nat) (input : Nat → Ty → Prop) (result : Ty) :=
  (Discovery.ViewHeader d fn →
    ∀ i (bound : i < fn.params.size), i < count →
      fn.params[i].type = none → fn.params[i].mode = .view →
        ∃ t, input i t ∧ Discovery.Retained env t) ∧
  (InferredResult env d fn → ValueResult env d result ∧
    ∀ i (bound : i < fn.params.size), i < count → fn.params[i].mode = .value →
      ∃ t, input i t ∧ Discovery.Copyable env t)

theorem policy_iff {input : Nat → Ty → Prop} {f : Facts}
    (slots : ∀ i (h : i < sig.params.size) ty, f.type sig.params[i].2.1 = some ty ↔ input i ty) :
    Entry w sig f t ↔ f.type sig.result = some t ∧ InputPolicy f.env w.decl w.function sig.params.size input t := by
  let ps := w.function.params.toList.zip sig.params.toList
  have at_ (i) : i < ps.length ↔ i < w.function.params.size ∧ i < sig.params.size := by simp [ps]; omega
  have pair (i) (h : i < ps.length) :
      ps[i] = (w.function.params[i]'((at_ i).mp h).1, sig.params[i]'((at_ i).mp h).2) := by simp [ps]
  constructor
  · rintro ⟨out, views, values⟩
    refine ⟨out, ?_, ?_⟩
    · intro hdr i b inside
      have h := (at_ i).mpr ⟨b, inside⟩
      have val := views hdr ps[i] (List.getElem_mem h)
      simpa only [pair, slots] using val
    intro need
    obtain ⟨ret, val⟩ := values need
    refine ⟨ret, ?_⟩
    intro i b inside
    have h := (at_ i).mpr ⟨b, inside⟩
    have ok := val ps[i] (List.getElem_mem h)
    simpa only [pair, slots] using ok
  · rintro ⟨out, views, values⟩
    refine ⟨out, ?_, ?_⟩
    · intro hdr p mem
      obtain ⟨i, b, rfl⟩ := List.getElem_of_mem mem
      obtain ⟨l, r⟩ := (at_ i).mp b
      simpa only [List.getElem_zip, Array.getElem_toList, slots] using views hdr i l r
    intro need
    obtain ⟨ret, val⟩ := values need
    refine ⟨ret, ?_⟩
    intro p mem
    obtain ⟨i, b, rfl⟩ := List.getElem_of_mem mem
    obtain ⟨l, r⟩ := (at_ i).mp b
    simpa only [List.getElem_zip, Array.getElem_toList, slots] using val i l r

end ViveProofs.Inference.Persistence
