-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Persistence.Rows

/-! The instance queue can add signatures under its reserved names.
    All other names retain their original slots. An authored body
    therefore keeps its return type throughout specialization. -/

namespace ViveProofs.Inference.Persistence

open Vive.Surface Vive.Surface.Elaboration
open Unification

open ViveProofs.Parser (Reads)
open ViveProofs.Effects.Generation (Sequence)

def Original (key : String) := ∀ (base : String) (i : Nat), base ++ "$instance" ++ toString i ≠ key

theorem original_of_name (plain : '$' ∉ key.toList) : Original key := by
  intro base i eq
  apply plain
  rw [← eq]
  have marker : '$' ∈ "$instance".toList := by decide
  simp [marker]

structure Across (q z : Problem) : Prop where
  update : Update q.store z.store
  env : z.env = q.env
  binder : z.binder? = q.binder?
  source : ∀ key, Original key → z.signatures[key]? = q.signatures[key]?

theorem Across.store (h : Across q z) : Retains q.store z.store := h.update.retains

theorem Progress.across (h : Progress q z) : Across q z := ⟨h.update, h.env, h.carries.binder, by rw [h.signatures]; intros; rfl⟩

theorem Across.refl (q : Problem) : Across q q := (Progress.refl q).across

theorem Across.then (h : Across q z) (k : Across z u) : Across q u :=
  ⟨h.update.then k.update, k.env.trans h.env, k.binder.trans h.binder, fun name orig => (k.source name orig).trans (h.source name orig)⟩

theorem Across.signature (h : Across q z) (source : Original w.decl.name.text) :
    Persistence.signature z w = Persistence.signature q w := by
  simp only [Persistence.signature, Std.HashMap.get!_eq_getElem!, Std.HashMap.getElem!_eq_getD_default,
    Std.HashMap.getD_eq_getD_getElem?, h.source _ source]

theorem Across.add (q : Problem) (sig : Signature) (base : String) (i : Nat) :
    Across q {q with signatures := q.signatures.insert (base ++ "$instance" ++ toString i) sig, constraints := #[], defaults := #[]} :=
  ⟨.refl _, rfl, rfl, fun name orig => by
    simp only [Std.HashMap.getElem?_insert, beq_iff_eq, orig base i, ↓reduceIte]⟩

theorem Progress.signature (h : Progress q z) (w : Work) : Persistence.signature z w = Persistence.signature q w := by
  unfold Persistence.signature
  rw [h.signatures]

/-- At this point in the solver, the known return for the name was
    supplied to the successful generation of its original row. -/
def Built (row : Inferred) (q : Problem) :=
  row.work.decl.value = .function row.work.function ∧ ∃ first final t,
    first.env = q.env ∧ Entry row.work (signature q row.work) (facts q) t ∧
      Reads (row.work.generate (signature q row.work) t) first row final

theorem Built.grow (h : Built row q) (stage : Across q z) (orig : Original row.work.decl.name.text) : Built row z := by
  obtain ⟨shape, first, final, ty, env, known_, run⟩ := h
  unfold Built
  rw [stage.signature orig, stage.env]
  exact ⟨shape, first, final, ty, env, known_.grow stage.env stage.store, run⟩

theorem infer_built (h : Reads (infer w) q row z) (shape : w.decl.value = .function w.function) : Built row z := by
  obtain ⟨start, t, known_, body⟩ := infer_entry h
  have schema := (infer_keeps w).success h
  have env := ((generate_body_keeps ..).success body).env
  unfold Built
  rw [generate_source body, schema.signature]
  exact ⟨shape, start, z, t, env.symm, known_.grow schema.env schema.store, body⟩

def Bodies (q : Problem) (rows : List Inferred) :=
  ∀ row ∈ rows, Original row.work.decl.name.text → Built row q

theorem Bodies.grow (h : Bodies q rows) (step : Across q z) : Bodies z rows :=
  fun r mem orig => (h r mem orig).grow step orig

def Shapes (workers : List Work) := ∀ w ∈ workers, w.decl.value = .function w.function

theorem bodies (steps : Sequence infer xs q rows z) (shape : Shapes xs) : Progress q z ∧ Bodies z rows := by
  induction steps with
  | nil => exact ⟨.refl _, by simp [Bodies]⟩
  | cons first more ih =>
    have p := (infer_keeps _).success first
    obtain ⟨later, tail⟩ := ih fun w h => shape w (.tail _ h)
    refine ⟨p.then later, ?_⟩
    intro row mem orig
    rcases List.mem_cons.mp mem with rfl | rest
    · exact (infer_built first (shape _ (.head _))).grow later.across orig
    · exact tail row rest orig

@[infer_steps] theorem formals_keeps (w : Work) : Preserving (Elaboration.formals w) := by
  unfold Elaboration.formals Work.addParameter
  retains_types

end ViveProofs.Inference.Persistence
