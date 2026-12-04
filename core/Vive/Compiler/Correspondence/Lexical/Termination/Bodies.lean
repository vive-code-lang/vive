-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Cursor

/-! Sufficient lexical obligations for termination. A declaration,
    assignment, branch or pattern needs the calls it may evaluate.
    Counted iteration has its own cursor proof. Other loops and
    labelled segments accept any well-founded descent relation. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
open SmallStep
def called (x : Option Scalar) := (x.map calls).getD []

def Bounded (ok : String → Prop) : Block → Prop
  | .labels e steps => Covered ok (calls e) ∧ (∀ i : Fin steps.size, Covered ok (called steps[i])) ∧ Descent (Labels.pass steps)
  | .done | .transfer .. => True
  | .declare _ _ e b | .assign _ _ e b | .effect _ e b => Covered ok (calls e) ∧ Bounded ok b
  | .inspect _ e _ cases_ b => Covered ok (calls e) ∧ (∀ i, Bounded ok (cases_ i)) ∧ Bounded ok b
  | .branch _ e y n b => Covered ok (calls e) ∧ Bounded ok y ∧ Bounded ok n ∧ Bounded ok b
  | .loop _ e body b => Covered ok (calls e) ∧ Bounded ok body ∧ Bounded ok b ∧ Descent (iteration e body.run)
  | .count _ _ e body b => Covered ok (calls e) ∧ Bounded ok body ∧ Bounded ok b
  | .ret _ e => Covered ok (called e)

variable {send : Dispatch ι ω} {env : ι}

private theorem label (child : Enters send env ok) (known : Covered ok (called e)) : Settles send env ((control ι).label size e) := by
  cases e
  · exact .blocked
  · exact .compute child (fun s => (value _ s known).handle)

theorem Bounded.settles (m : Bounded ok block) (child : Enters send env ok) : Settles send env ((control ι).block block) := by
  induction block
  case done | transfer => exact .pure
  case labels first steps =>
    have launch : Settles send env (.compute (Labels.segment steps.size first)) := .compute child (fun s => (value _ s m.1).handle)
    have follow (i : Fin steps.size) : Settles send env ((control ι).label steps.size steps[i]) := label child (m.2.1 i)
    exact (launch.seq (((Settles.indexed follow).loop m.2.2).cases .pure)).seq .pure
  case declare _ d e _ ih =>
    exact (Settles.compute child (fun s => (value (.restrict d e) s m.1).handle)).after ((ih m.2).seq .pure)
  case assign _ d e _ ih => exact (Settles.compute child (fun s => (value (.restrict d e) s m.1).handle)).after (ih m.2)
  case effect ih => exact (Settles.compute child (fun s => (value _ s m.1).handle)).after (ih m.2)
  case inspect cases_ rest => exact (Settles.inspect m.1 child (fun i => cases_ i (m.2.1 i))).after (rest m.2.2)
  case branch y n b => exact (Settles.select m.1 child (y m.2.1) (n m.2.2.1)).after (b m.2.2.2)
  case loop inner rest => exact ((Settles.iteration m.1 child (inner m.2.1)).loop m.2.2.2).after (rest m.2.2.1)
  case count body rest ih it => exact Settles.count m.1 child (ih m.2.1) (it m.2.2) (counted _ body)
  case ret e =>
    cases e
    · exact .compute child (fun _ => Knows.done)
    · exact .compute child (fun s => (value _ s m).handle)

theorem Bounded.invoke {proc : Procedure} (m : Bounded ok proc.body) (child : Enters send env ok) :
    Ends send (fun _ => True) (SmallStep.invoke env proc xs) := by
  have ready : Settles send env ((control ι).procedure proc) := Settles.seq .pure ((m.settles child).cases .pure)
  apply Ends.seq (ready xs)
  rintro (_|(_|_|_)) _ <;> first | exact .blocked | exact .done True.intro

end Termination

end Vive.Compiler.Correspondence.Lexical
