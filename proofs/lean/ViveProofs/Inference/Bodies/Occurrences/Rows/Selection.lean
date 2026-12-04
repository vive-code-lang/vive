-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Rows.Reports
import ViveProofs.Inference.Bodies.Occurrences.Rows.Publication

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
    Finalization.Ready q r c ↔ Chosen s ws w ⟨c,r.stored⟩ :=
  Rules.Faithful.selects h env_ c

theorem Faithful.ready (h : Faithful s ws q w r) (e : q.env = s.env) :
    (∃ x, Chosen s ws w x) ↔ ∃ c, Finalization.Ready q r c :=
  Rules.Faithful.ready h e

theorem complete_iff (form : Checking.Plain (specification work env ts) work r) (run : Setup.Computes work env ext ts rows out) :
    Complete (specification work env ts) work ↔ Finalization.Enough out rows :=
  Rules.complete_iff (models form run).env (reports form run)

def Identifies (s : Schema) (ws : Array Work) (w : Work) (f : CheckedFunction) :=
  Output.location f = Output.source w ∧ ∃ r, Chosen s ws w r ∧ r.chart = Finalization.visible f

def Delivered (s : Schema) (ws : Array Work) (fs : Array CheckedFunction) := Paired (Identifies s ws) ws fs

theorem Delivered.complete (h : Delivered s ws fs) : Complete s ws :=
  Rules.Delivered.complete (s := ordinary s ws) h

theorem delivered (form : Checking.Plain (specification work env ts) work r)
    (run : Setup.Computes work env ext ts rows q) (output : Parser.Reads (Output.emitAll ts rows) q fs z) :
    Delivered (specification work env ts) work fs :=
  Rules.delivered (models form run).env (reports form run) run output

end ViveProofs.Inference.Bodies.Occurrences.Rows
