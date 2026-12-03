-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Persistence.Across
import ViveProofs.Inference.Headers.Decide

/-! The contract required on entry to a procedure can be decided
    entirely in terms of source positions. Immediately after private
    discovery this is an equivalence. Successful intervening bodies
    retain every answer that makes the entry check succeed. -/

namespace ViveProofs.Inference.Persistence

open Vive.Surface Vive.Surface.Elaboration
open Unification

open ViveProofs.Parser (Reads)

def Available (w : Work) (q : Problem) (t : Ty) := ∃ z, Reads (w.checkContract (signature q w)) q t z

theorem Available.grow (h : Available w q t) (later : Progress q z) : Available w z t := by
  have input := ((checkContract_iff ..).mp h).grow later.env later.store
  unfold Available signature
  rw [later.signatures]
  exact (checkContract_iff ..).mpr input

def ReadyWith (env : TypeEnv) (answer : Headers.Address → Ty → Prop) (w : Work) (t : Ty) :=
  let atPosition (i) := answer (w.decl.name.text,i)
  atPosition w.function.params.size t ∧ InputPolicy env w.decl w.function w.function.params.size atPosition t

def Ready (s : Headers.Schema) (ds : Array Decl) := ReadyWith s.env (Headers.Answer s ds)

theorem available_with {answer : Headers.Address → Ty → Prop}
    (answers : ∀ a t, Headers.readPosition q a = some t ↔ answer a t) (env : q.env = types_)
    (found : q.signatures[w.decl.name.text]? = some sig) (count : sig.params.size = w.function.params.size) :
    Available w q t ↔ ReadyWith types_ answer w t := by
  let atPosition (i) := answer (w.decl.name.text,i)
  have slot {i v} (ref : Headers.reference q (w.decl.name.text, i) = some v) (ty : Ty) :
      (facts q).type v = some ty ↔ atPosition i ty := by
    have h := answers (w.decl.name.text,i) ty
    simpa [Headers.readPosition, ref, facts] using h
  have head : signature q w = sig := by
    simp [signature, Std.HashMap.get!_eq_getElem!, Std.HashMap.getElem!_eq_getD_default,
      Std.HashMap.getD_eq_getD_getElem?, found]
  have items := policy_iff (w := w) (t := t) (input := atPosition) fun i bound ty =>
    slot (Headers.reference_param found i bound) ty
  unfold Available
  rw [head, checkContract_iff, items, slot (Headers.reference_result found), count]
  have e : (facts q).env = types_ := env
  rw [e]
  rfl

theorem available_iff (answers : Headers.Answers s ds q) (env : q.env = s.env)
    (found : q.signatures[w.decl.name.text]? = some sig) (count : sig.params.size = w.function.params.size) :
    Available w q t ↔ Ready s ds w t := available_with answers env found count

theorem after_prepare_with (ok : prepare work env ext ts = .ok checker)
    (read : Reads (privateInputs (Headers.declarations work)) checker.problem () u)
    (unique : Headers.UniqueNames work) (source : Headers.Supplies work env ts answer) (mem : w ∈ work) :
    Available w u t ↔ ReadyWith env answer w t := by
  obtain ⟨sig,found,layout⟩ := Headers.prepared_row ok unique mem
  have parameters := congrArg (fun row : Headers.Plan => row.inputs.length) layout
  simp only [Headers.layout,Headers.source,List.length_map,Array.length_toList] at parameters
  have stage := (privateInputs_keep _).success read
  exact available_with (source ok read) (stage.env.trans (Headers.prepared ok).env) (stage.signatures ▸ found) parameters

theorem after_prepare (ok : prepare work env ext ts = .ok checker)
    (read : Reads (privateInputs (Headers.declarations work)) checker.problem () u)
    (unique : Headers.UniqueNames work)
    (source : Headers.Recognized (Headers.specification work env ts) (Headers.declarations work))
    (mem : w ∈ work) :
    Available w u t ↔ Ready (Headers.specification work env ts) (Headers.declarations work) w t :=
  after_prepare_with ok read unique source.supplies mem

/-- On a legal group with distinct names and a compatible derivation,
    each contract is initially available exactly when its result and
    required parameter positions have the specified source answers. -/
theorem contracts_iff (legal : Headers.LegalHeaders work env ext) (unique : Headers.UniqueNames work)
    (source : Headers.Recognized (Headers.specification work env ts) (Headers.declarations work)) :
    ∃ checker u, prepare work env ext ts = .ok checker ∧
      privateInputs (Headers.declarations work) checker.problem = .ok () u ∧
      ∀ w ∈ work, ∀ t, Available w u t ↔ Ready (Headers.specification work env ts) (Headers.declarations work) w t := by
  obtain ⟨c, q, ok, more, _⟩ := Headers.infer_positions legal source
  exact ⟨c, q, ok, more, fun _ mem _ => after_prepare ok more unique source mem⟩

/-- A ready contract remains available when the ordinary body pass
    reaches it, after any successful prefix of other procedures. -/
theorem Ready.after_prefix (h : Ready (Headers.specification work env ts) (Headers.declarations work) w t)
    (ok : prepare work env ext ts = .ok checker)
    (init : Reads (privateInputs (Headers.declarations work)) checker.problem () u)
    (unique : Headers.UniqueNames work)
    (source : Headers.Recognized (Headers.specification work env ts) (Headers.declarations work))
    (mem : w ∈ work)
    (prior : ViveProofs.Effects.Generation.Sequence infer workers u rows z) : Available w z t := by
  have progress {q u : Problem} {rs ws} (steps : ViveProofs.Effects.Generation.Sequence infer ws q rs u) :
      Progress q u := by
    induction steps with
    | nil => exact .refl _
    | cons first _ ih => exact ((infer_keeps _).success first).then ih
  exact ((after_prepare ok init unique source mem).mpr h).grow (progress prior)

end ViveProofs.Inference.Persistence
