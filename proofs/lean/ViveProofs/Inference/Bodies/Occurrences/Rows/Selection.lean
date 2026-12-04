-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Rows.Reports
import ViveProofs.Inference.Bodies.Finalization.All

/-! A procedure is ready to publish exactly when its
    lexical typing has one possible report and the
    constant obligations of that report are satisfied. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Rows
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (Schema specification)
open Finalization (Chart Permitted)
open ViveProofs.Surface.Rewrite (Paired)

def Chosen (s : Schema) (ws : Array Work) (w : Work) (r : Report) :=
  (∀ x, Possible s ws w x ↔ x = r) ∧ Finalization.Permitted s.env w r.stored r.chart

def Complete (s : Schema) (ws : Array Work) := ∀ w ∈ ws, ∃ r, Chosen s ws w r

theorem Chosen.unique (a : Chosen s ws w x) (b : Chosen s ws w y) : x = y := (b.1 x).mp ((a.1 x).mpr rfl)

theorem Faithful.selects (h : Faithful s ws q w r) (env_ : q.env = s.env) (c : Chart) :
    Finalization.Ready q r c ↔ Chosen s ws w ⟨c,r.stored⟩ := by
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

theorem Faithful.ready (h : Faithful s ws q w r) (e : q.env = s.env) :
    (∃ x, Chosen s ws w x) ↔ ∃ c, Finalization.Ready q r c := by
  constructor
  · rintro ⟨x,chosen⟩
    obtain ⟨σ,m⟩ := Finalization.inhabited q
    cases (chosen.1 _).mp (h.model m)
    exact ⟨_,(h.selects e _).mpr chosen⟩
  · rintro ⟨c,k⟩
    exact ⟨_,(h.selects e c).mp k⟩

theorem complete_iff (form : Checking.Plain (specification work env ts) work r) (run : Setup.Computes work env ext ts rows out) :
    Complete (specification work env ts) work ↔ Finalization.Enough out rows := by
  have m := models form run
  have h := m.faithful (Checking.produced form run).evidence.valid
  exact Paired.forall_iff (h.adapt (fun _ _ _ f => f.ready m.env))

def Identifies (s : Schema) (ws : Array Work) (w : Work) (f : CheckedFunction) :=
  Output.location f = Output.source w ∧ ∃ r, Chosen s ws w r ∧ r.chart = Finalization.visible f

def Delivered (s : Schema) (ws : Array Work) (fs : Array CheckedFunction) := Paired (Identifies s ws) ws fs

theorem Delivered.complete (h : Delivered s ws fs) : Complete s ws := by
  intro w hit
  obtain ⟨f,_,_,r,selected,_⟩ := h.mem_left hit
  exact ⟨r,selected⟩

theorem delivered (form : Checking.Plain (specification work env ts) work r)
    (run : Setup.Computes work env ext ts rows q) (output : Parser.Reads (Output.emitAll ts rows) q fs z) :
    Delivered (specification work env ts) work fs := by
  have m := models form run
  have first := m.faithful (Checking.produced form run).evidence.valid
  have rest := Finalization.recorded (Finalization.shared run) output
  refine ⟨first.1.trans rest.1,?_⟩
  intro i a c
  have b := first.1 ▸ a
  have p := first.2 i a b
  have eq := congrArg (fun xs : List (String × Decl) => xs[i]?) (Output.aligned run output)
  have loc : Output.location fs[i] = Output.source work[i] := by simpa [a,c] using eq
  exact ⟨loc,_,(p.selects m.env _).mp (rest.2 i b c),rfl⟩

end ViveProofs.Inference.Bodies.Occurrences.Rows
