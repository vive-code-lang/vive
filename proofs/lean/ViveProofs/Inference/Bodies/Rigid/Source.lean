-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Rigid.Header
import ViveProofs.Inference.Bodies.Rigid.Solver
import ViveProofs.Inference.Bodies.Occurrences.Rows.Source

/-! The source rule for a package scheme under its written
    signature. A candidate has a lexical typing with the
    selected conversion hints and the associated report of
    types, targets and stores. The interval must admit the
    unique candidate's operations and constants. -/
namespace ViveProofs.Inference.Bodies.Rigid
open Vive.Surface Vive.Surface.Elaboration Unification

open Conversions (Hints Heads targets Selects)
open Conversions.Groups (Procedure)
open Occurrences.Rows (Report)

def destinations (a : Ty) := targets {} (some a)

def heads (a : Ty) : Heads := ⟨fun n => destinations a n = some a,destinations a⟩

def Form (a : Ty) (w : Work) :=
  ∃ xs, w.function.body = .statements xs ∧ Blocks.Forms (heads a).allowed {} xs

def Typing (w : Work) (t : NumericTemplate) (a : Ty) :=
  Procedure (destinations a) {} (some a) w (scopeOf w t a)

def suggestions (w : Work) (t : NumericTemplate) (a : Ty) (hs : Hints) :=
  ∃ ds, Typing w t a hs ds

def catalog (w : Work) (t : NumericTemplate) (a : Ty) :=
  Occurrences.withDomains (destinations a) (scopeOf w t a).procedures

def Candidates (w : Work) (t : NumericTemplate) (a : Ty) : Choices :=
  fun ds r => (∃ hs, Typing w t a hs ds ∧ Selects (suggestions w t a) hs) ∧
    Occurrences.Rows.Describes (catalog w t a) w ds r

def Typed (w : Work) (t : NumericTemplate) (a : Ty) (r : Report) (d : NumericDomain) :=
  Accepted (Candidates w t a) {} a w r d

theorem Typed.source (h : Typed w t a r d) : ∃ ds, Candidates w t a ds r :=
  let ⟨ds,eq,_⟩ := h; ⟨ds,(eq ds r).mpr ⟨rfl,rfl⟩⟩

theorem Typed.unique (p : Typed w t a r d) (q : Typed w t a s e) : s = r :=
  let ⟨_,eq,_⟩ := p; let ⟨ds,h⟩ := q.source; ((eq ds s).mp h).2

end ViveProofs.Inference.Bodies.Rigid
