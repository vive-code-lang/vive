-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Finalization.Ground

/-! Finalization succeeds exactly when the candidate’s
    observed cells have common values in all solutions
    and the constant check accepts their interpretation. -/
namespace ViveProofs.Inference.Bodies.Finalization
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Parser (Reads reads_bind)
open Persistence (signature)

def Final (q : Problem) (row : Inferred) (σ : Assignment) (f : CheckedFunction) :=
  Agrees q σ (required q row) ∧ ground q row σ = .ok f

private theorem ground_iff : ground q row σ = .ok f ↔
    let sig := signature q row.work
    let v := values row sig σ
    ∃ c, fold q row v = .ok c ∧ make row v c (σ sig.result) = f := by
  unfold ground
  dsimp only
  cases fold q row (values row (signature q row.work) σ) <;> simp [Bind.bind,pure,Except.bind,Except.pure]

private theorem lift (a : Except String α) (q : Problem) (r : α) (z : Problem) :
    Reads (liftM a) q r z ↔ a = .ok r ∧ q = z := by
  cases a with
  | error err => simp [Reads,liftM,monadLift]
  | ok v => rw [Except.ok.injEq]; exact ViveProofs.Parser.reads_pure v

def continuation (q : Problem) (row : Inferred) (v : Values) : Solve CheckedFunction := do
  let c ← liftM (fold q row v)
  return make row v c (←result q row c)

private theorem rest {q : Problem} (m : Model r.store σ) (v : Values) :
    (∃ z, Reads (continuation q row v) r f z) ↔
      Agrees r σ [(signature q row.work).result] ∧
      ∃ c, fold q row v = .ok c ∧ make row v c (σ (signature q row.work).result) = f := by
  have read_ (c) := ((result_query q row c).map (make row v c)).result m f
  unfold continuation
  simp only [bind_pure_comp]
  cases h : fold q row v with
  | error err => simp [reads_bind,lift]
  | ok c =>
    simp only [reads_bind,lift,Except.ok.injEq,and_assoc,exists_eq_left]
    simpa [eq_comm] using read_ c

theorem finish_model {q : Problem} (m : Model q.store σ) (row : Inferred) (f : CheckedFunction) :
    (∃ z, Reads (Elaboration.finish row) q f z) ↔ Final q row σ f := by
  let s := start q row
  let sig := signature q row.work
  have fit : Model s.store σ := m
  have run (z) : Reads (Elaboration.finish row) q f z ↔ Reads (read row sig >>= continuation q row) s f z := by
    unfold Reads
    rw [stages]
    rfl
  simp only [run,Final,ground_iff,required,append,and_assoc]
  have a := query row sig
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨v,t,one,last⟩ := (reads_bind ..).mp h
    obtain ⟨fixed,rfl⟩ := (a.result fit _).mp ⟨t,one⟩
    have kept := a.same.success one
    obtain ⟨det,eval⟩ := (rest (kept.models.symm ▸ fit) _).mp ⟨z,last⟩
    exact ⟨fixed,(unchanged kept).mp det,eval⟩
  · rintro ⟨fixed,det,eval⟩
    obtain ⟨t,one⟩ := (a.result fit _).mpr ⟨fixed,rfl⟩
    have kept := a.same.success one
    obtain ⟨z,last⟩ := (rest (q := q) (row := row) (kept.models.symm ▸ fit) _).mpr ⟨(unchanged kept).mpr det,eval⟩
    exact ⟨z,(reads_bind ..).mpr ⟨_,t,one,last⟩⟩

theorem inhabited (q : Problem) : ∃ σ, Model q.store σ := ⟨_,resolve_fits _ (fun _ => boolTy)⟩

theorem finish_iff (q : Problem) (row : Inferred) (f : CheckedFunction) :
    (∃ z, Reads (Elaboration.finish row) q f z) ↔ ∀ σ, Model q.store σ → Final q row σ f := by
  refine ⟨fun ok σ m => (finish_model m row f).mp ok,?_⟩
  intro ok
  obtain ⟨σ,m⟩ := inhabited q
  exact (finish_model m row f).mpr (ok σ m)

end ViveProofs.Inference.Bodies.Finalization
