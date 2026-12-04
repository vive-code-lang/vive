-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Finalization.Ordinary
import ViveProofs.Inference.Bodies.Finalization.Conditions

/-! Monomorphic emission is possible exactly when each
    row has a common chart whose constants are valid.
    Every returned function carries that row's chart. -/
namespace ViveProofs.Inference.Bodies.Finalization
open Vive.Surface Vive.Surface.Elaboration Unification

open Inference.Templates (Table)
open ViveProofs.Surface.Rewrite (Paired Ordered)

theorem normalized_ready (ts rows r) : Ready q (normalized rows ts r) = Ready q r := by
  unfold Ready Common
  rw [normalized_chart]
  rfl

theorem emitted {q : Problem} (mono : Mono q) (m : Model q.store σ)
    (h : Emitted q σ {rows} ts r f) : Ready q r (visible f) := by
  obtain ⟨u,ok,rfl⟩ := h
  obtain ⟨z,run⟩ := (finish_model m _ _).mpr ok
  rw [visible_origin,←normalized_ready ts rows r]
  exact (agrees_with mono _ _).mp ⟨u,z,run,rfl⟩

theorem emit_ready {q : Problem} (mono : Mono q) (m : Model q.store σ) (h : Ready q r c) (ts rows) :
    ∃ f, Emitted q σ {rows} ts r f := by
  rw [←normalized_ready ts rows r] at h
  obtain ⟨u,z,run,_⟩ := (agrees_with mono _ _).mpr h
  exact ⟨_,u,(finish_model m _ _).mp ⟨z,run⟩,rfl⟩

def Enough (q : Problem) (rows : Array Inferred) := ∀ r ∈ rows, ∃ c, Ready q r c

private theorem choose {p : α → β → Prop} {xs : Array α} (each : ∀ x ∈ xs, ∃ y, p x y) : ∃ ys, Paired p xs ys := by
  have all (xs : List α) (h : ∀ x ∈ xs, ∃ y, p x y) : ∃ ys, Ordered p xs ys := by
    induction xs with
    | nil => exact ⟨[],by simp [Ordered]⟩
    | cons x xs ih =>
      obtain ⟨y,one⟩ := h x (.head _)
      obtain ⟨ys,rest⟩ := ih (fun a k => h a (.tail _ k))
      exact ⟨y::ys,Ordered.cons.mpr ⟨one,rest⟩⟩
  obtain ⟨ys,both⟩ := all xs.toList (fun x k => each x (Array.mem_toList.mp k))
  exact ⟨ys.toArray,by simpa using both.arrays⟩

theorem recorded (mono : Mono q) (read_ : Parser.Reads (Output.emitAll ts rows) q fs z) :
    Paired (fun r f => Ready q r (visible f)) rows fs := by
  obtain ⟨σ,m⟩ := inhabited q
  have all := (emit_all mono.1 m _).mp ⟨z,read_⟩
  exact all.adapt (fun _ _ _ h => emitted mono m h)

theorem enough_iff (mono : Mono q) (rows) (ts : Table) :
    (∃ fs z, Parser.Reads (Output.emitAll ts rows) q fs z) ↔ Enough q rows := by
  constructor
  · rintro ⟨fs,z,ok⟩ r m
    obtain ⟨f,_,h⟩ := (recorded mono ok).mem_left m
    exact ⟨visible f,h⟩
  · intro enough
    obtain ⟨σ,m⟩ := inhabited q
    obtain ⟨fs,vals⟩ := choose (fun r hit => let ⟨_,p⟩ := enough r hit; emit_ready mono m p ts rows)
    exact ⟨fs,(emit_all mono.1 m rows).mpr vals⟩

end ViveProofs.Inference.Bodies.Finalization
