-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Declarations.Bindings
import ViveProofs.Inference.Bodies.Checking.Terms

/-! A snapshot supplies the lexical and procedure types of
    a ground assignment. The independent body contributes
    the lexical scope flags and the transfer depth. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (Data Snapshot)
open Discovery (language width Inputs Locals)

def procedures (q : Data) (σ : Assignment) (key : String) := q.signatures[key]?.map (contract σ)

def view (q : Data) (σ : Assignment) (w : World) := {w with locals := Discovery.named q σ,procedures := procedures q σ}

def Places (q : Data) (σ : Assignment) (w : World) := view q σ w = w

theorem signature_set (h : language q = language z) : q.signatures = z.signatures := congrArg (fun l => l.calls.signatures) h

theorem same (lang : language q = language z) (vars : q.locals = z.locals) : view q = view z := by
  unfold view procedures
  rw [Discovery.named_eq vars,signature_set lang]

theorem stable_contract (terms : Discovery.HeaderSlots n f) (old : AgreesOn n σ τ) : contract τ f = contract σ f := by
  have inputs := terms.args old
  have result := old f.result terms.1
  change Contract.mk (Discovery.actualTypes τ f) _ = Contract.mk (Discovery.actualTypes σ f) _
  rw [inputs,result]

theorem captured {q : Data} (hs : Discovery.Headers (width q) (language q)) (ls : Locals q) :
    Captures (width q) (fun σ => view q σ w) := by
  intro σ τ old
  have values : procedures q τ = procedures q σ := by
    funext k
    cases hit : q.signatures[k]? with
    | none => simp [procedures,hit]
    | some f => simp [procedures,hit,stable_contract (hs k f hit) old]
  simp [view,values,ls.stable σ τ old]

theorem enclosing (q : Data) (σ : Assignment) (w : World) :
    view q σ (Blocks.enterScope w) = Blocks.enterScope (view q σ w) := rfl

theorem deeper (q : Data) (σ : Assignment) (w : World) :
    view q σ (Blocks.enterLoop w) = Blocks.enterLoop (view q σ w) := rfl

theorem Places.enclosing (h : Places q σ w) : Places q σ (Blocks.enterScope w) := congrArg Blocks.enterScope h
theorem Places.deeper (h : Places q σ w) : Places q σ (Blocks.enterLoop w) := congrArg Blocks.enterLoop h

theorem writing {q : Snapshot old} {ty : Ty} (t : Token) (idx : Bool) (i : Var) (σ : Assignment) :
    view (Discovery.introduce q t i) σ (Blocks.install w t.text ty idx) = Blocks.install (view q σ w) t.text (σ i) idx := by
  have eq : Discovery.named (Discovery.introduce q t i) σ = (Blocks.install (view q σ w) t.text (σ i) idx).locals := by
    rw [Declarations.install_locals,Discovery.introduce_named]
    rfl
  unfold view
  rw [eq]
  rfl

end ViveProofs.Inference.Bodies.Replacements
