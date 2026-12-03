-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Reader
import Vive.Core.Reference.Library.Transfer.Landing

/-! Traverse a caller between provider boundaries. Each
    boundary exposes the prepared operands, then resumes
    with symbolic templates justified by that response.
    This supports tagged payloads whose shape is learned
    from an earlier callback. -/
namespace Vive.Core.Reference.Library.Dialogue

namespace Stages
open Provider (Execution Oracle)
variable {q : CheckedProc} {oracle : Oracle σ}

abbrev Point := Transfer.Point Scalar (Adapter.Payload Scalar Key)
def first (q : CheckedProc) (s : Cells) : Point := Transfer.Point.first q s
def Point.frame (i : Point) (q : CheckedProc) := site q i.pc i.slots
abbrev Runs (point : Point) (p : Checked) (q : CheckedProc) (oracle : Oracle σ) (e : Env) :=
  Execution p e.policy oracle (point.frame q e) [] e.mem

theorem entered (clear : VacantLocals q q.decl.locals.length) :
    (first q s).frame q e = Machine.frame q (e.slots s) := by
  change Machine.Frame.mk q 0 ((world e).slots (s.enter q.decl.locals.length)) = _
  rw [(world e).enter _ clear]
  rfl

abbrev Call (p : Checked) (q : CheckedProc) (point : Point) (symbol : String) (input : Cells) :=
  Transfer.Call world p q point symbol input

def call? (p : Checked) (q : CheckedProc) (point : Point) (symbol : String) (input : Cells) : Option (Call p q point symbol input) :=
  Transfer.call? (localReader p) q point symbol input

variable {point : Point} {e : Env} {input : Cells}

def Call.next (c : Call p q point symbol input) (tag : Bool) (outputs : Cells) : Point :=
  c.resume tag (shifted c.pre.out) outputs

def bind (e : Env) (out : Reference.Effect) := e.bind out.slots out.mem

theorem Call.responds (c : Call p q point symbol input) (actual : Runs point p q oracle e h stop m k) :
    ∃ out mid, oracle (.external symbol) (e.slots input) e.mem h out mid ∧
      ∀ cells, cells.size = input.size → Prefix ((bind e out).slots cells) out.slots →
        Runs (c.next out.ok cells) p q oracle (bind e out) mid stop m k := by
  obtain ⟨out,mid,sent,next⟩ := c.replies actual
  exact ⟨out,mid,sent,fun cells width val => next (world (bind e out)) _ cells (e.shifted _) width val⟩

def Finish (p : Checked) (q : CheckedProc) (point : Point) (tag : Bool) (slots : Cells) :=
  ∀ {σ : Type} {oracle : Oracle σ} {e h stop m k}, Runs point p q oracle e h stop m k →
    ∃ out, stop = .returned tag out ∧ Prefix (e.slots slots) out ∧ m = e.mem ∧ k = h

def finish? (p : Checked) (q : CheckedProc) (point : Point) (tag : Bool) (slots : Cells) :
    Option (PLift (Finish p q point tag slots)) := do
  let res ← Transfer.finish? (localReader p) q point tag slots
  return ⟨by
    intro σ oracle e host stop mem k ran
    exact res.output ran⟩

end Stages

end Vive.Core.Reference.Library.Dialogue
