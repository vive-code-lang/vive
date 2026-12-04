-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Rows.Rules
import ViveProofs.Inference.Bodies.Finalization.All
import ViveProofs.Inference.Bodies.Output.Emitted

/-! A family of source reports determines whether the
    compiler can finalize each row. The returned
    charts are its unique constant-admissible reports. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Rows
open Vive.Surface Vive.Surface.Elaboration Unification

open Finalization (Chart Permitted)
open ViveProofs.Surface.Rewrite (Paired)

namespace Rules

def Chosen (s : Rules) (w : Work) (r : Report) :=
  (∀ x, Possible s w x ↔ x = r) ∧ Finalization.Permitted s.env w r.stored r.chart

def Complete (s : Rules) (ws : Array Work) := ∀ w ∈ ws, ∃ r, Chosen s w r

theorem Chosen.unique (a : Chosen s w x) (b : Chosen s w y) : x = y := (b.1 x).mp ((a.1 x).mpr rfl)

theorem Faithful.selects (h : Faithful s q w r) (env_ : q.env = s.env) (c : Chart) :
    Finalization.Ready q r c ↔ Chosen s w ⟨c,r.stored⟩ := by
  unfold Finalization.Ready Chosen
  rw [env_,h.name]
  apply and_congr_left
  intro _
  constructor
  · intro fix x
    have eq (σ) (m : Model q.store σ) : emitted q r σ = ⟨c,r.stored⟩ := by simp [emitted,fix σ m]
    constructor
    · intro prop
      obtain ⟨σ,m,rfl⟩ := (h.choices _).mp prop
      exact eq σ m
    · intro same_
      obtain ⟨σ,m⟩ := Finalization.inhabited q
      exact (h.choices _).mpr ⟨σ,m,(eq σ m).trans same_.symm⟩
  · exact fun k σ m => congrArg Report.chart ((k _).mp (h.model m))

theorem Faithful.ready (h : Faithful s q w r) (e : q.env = s.env) :
    (∃ x, Chosen s w x) ↔ ∃ c, Finalization.Ready q r c := by
  constructor
  · rintro ⟨x,chosen⟩
    obtain ⟨σ,m⟩ := Finalization.inhabited q
    cases (chosen.1 _).mp (h.model m)
    exact ⟨_,(h.selects e _).mpr chosen⟩
  · rintro ⟨c,k⟩
    exact ⟨_,(h.selects e c).mp k⟩

theorem complete_iff (same : q.env = s.env) (f : Paired (Faithful s q) work rows) : Complete s work ↔ Finalization.Enough q rows :=
  Paired.forall_iff (f.adapt (fun _ _ _ k => k.ready same))

def Identifies (s : Rules) (w : Work) (f : CheckedFunction) :=
  Output.location f = Output.source w ∧ ∃ r, Chosen s w r ∧ r.chart = Finalization.visible f

def Delivered (s : Rules) (ws : Array Work) (fs : Array CheckedFunction) := Paired (Identifies s) ws fs

theorem Delivered.complete (h : Delivered s ws fs) : Complete s ws := by
  intro w hit
  obtain ⟨f,_,_,r,selected,_⟩ := h.mem_left hit
  exact ⟨r,selected⟩

theorem delivered (env_ : q.env = s.env) (first : Paired (Faithful s q) work rows)
    (run : Setup.Computes work types_ ext ts rows q) (output : Parser.Reads (Output.emitAll ts rows) q fs z) :
    Delivered s work fs := by
  have rest := Finalization.recorded (Finalization.shared run) output
  refine ⟨first.1.trans rest.1,?_⟩
  intro i a c
  have b := first.1 ▸ a
  have p := first.2 i a b
  have eq := congrArg (fun xs : List (String × Decl) => xs[i]?) (Output.aligned run output)
  have loc : Output.location fs[i] = Output.source work[i] := by simpa [a,c] using eq
  exact ⟨loc,_,(p.selects env_ _).mp (rest.2 i b c),rfl⟩

end Rules

end ViveProofs.Inference.Bodies.Occurrences.Rows
