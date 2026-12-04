-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Finalization.Frame
import ViveProofs.Surface.Rewrite.Arrays
import ViveProofs.Inference.Bodies.Output.Requests

/-! Each queued row is specialized at its recorded sites.
    The exact emission criterion pairs its model with
    the corresponding checked function in source order. -/
namespace ViveProofs.Inference.Bodies.Finalization
open Vive.Surface Vive.Surface.Elaboration Unification

open Inference.Templates (Table)
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Surface.Rewrite (Ordered Paired)

def instanceRow (pl : Instances) (ts : Table) (row : Inferred) :=
  row.specialize ts (pl.target.getD row.work.decl.name.text {})

def origin (pl : Instances) (f : CheckedFunction) := {f with templateOrigin := pl.origins[f.decl.name.text]?}

def Emitted (q : Problem) (σ : Assignment) (pl : Instances) (ts : Table) (row : Inferred) (f : CheckedFunction) :=
  ∃ x, Final q (instanceRow pl ts row) σ x ∧ origin pl x = f

theorem Frame.emitted (h : Frame q z) : Emitted z = Emitted q := by unfold Emitted; rw [h.same]

theorem emit_frame {q : Problem} {pl : Instances} (mono : q.binder? = none) (ok : Parser.Reads (pl.emit ts row) q f z) : Frame q z := by
  unfold Instances.emit at ok
  obtain ⟨_,_,run,last⟩ := (reads_bind ..).mp ok
  cases last
  exact finish_frame mono run

theorem emit_model {q : Problem} {pl : Instances} (m : Model q.store σ) :
    (∃ z, Parser.Reads (pl.emit ts row) q f z) ↔ Emitted q σ pl ts row f := by
  unfold Instances.emit
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨x,_,run,last⟩ := (reads_bind ..).mp h
    exact ⟨x,(finish_model m _ _).mp ⟨_,run⟩,((ViveProofs.Parser.reads_pure ..).mp last).1⟩
  · rintro ⟨x,t,rfl⟩
    obtain ⟨z,run⟩ := (finish_model m _ _).mpr t
    exact ⟨z,(reads_bind ..).mpr ⟨x,z,run,rfl⟩⟩

private theorem series {q : Problem} {pl : Instances} (mono : q.binder? = none) (m : Model q.store σ) (xs : List Inferred) :
    (∃ z, Parser.Reads (xs.mapM (pl.emit ts)) q ys z) ↔ Ordered (Emitted q σ pl ts) xs ys := by
  induction xs generalizing q ys with
  | nil => cases ys <;> simp [Ordered]
  | cons x xs ih =>
    rw [List.mapM_cons]
    constructor
    · rintro ⟨z,h⟩
      obtain ⟨y,u,one,tail⟩ := (reads_bind ..).mp h
      obtain ⟨rest,_,run,last⟩ := (reads_bind ..).mp tail
      cases last
      have fr := emit_frame mono one
      have after := (ih (fr.binder.trans mono) (fr.store.models.symm ▸ m)).mp ⟨_,run⟩
      rw [fr.emitted] at after
      exact Ordered.cons.mpr ⟨(emit_model m).mp ⟨_,one⟩,after⟩
    · intro rel
      cases ys with
      | nil => simp [Ordered] at rel
      | cons y ys =>
        obtain ⟨head,tail⟩ := Ordered.cons.mp rel
        obtain ⟨u,first⟩ := (emit_model m).mpr head
        have fr := emit_frame mono first
        rw [←fr.emitted] at tail
        obtain ⟨z,more⟩ := (ih (fr.binder.trans mono) (fr.store.models.symm ▸ m)).mpr tail
        exact ⟨z,(reads_bind ..).mpr ⟨y,u,first,(reads_bind ..).mpr ⟨ys,z,more,rfl⟩⟩⟩

theorem emit_all {q : Problem} {pl : Instances} (mono : q.binder? = none) (m : Model q.store σ) (rs : Array Inferred) :
    (∃ z, Parser.Reads (rs.mapM (pl.emit ts)) q fs z) ↔ Paired (Emitted q σ pl ts) rs fs := by
  rw [Array.mapM_eq_mapM_toList]
  simp only [ViveProofs.Parser.reads_map]
  constructor
  · rintro ⟨z,x,h,rfl⟩
    simpa using ((series mono m _).mp ⟨z,h⟩).arrays
  · intro rel
    obtain ⟨z,run⟩ := (series mono m _).mpr rel.lists
    exact ⟨z,fs.toList,run,by simp⟩

end ViveProofs.Inference.Bodies.Finalization
