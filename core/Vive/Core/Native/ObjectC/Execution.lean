-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Writing
import Vive.Core.Native.ObjectC.Opening

namespace Vive.Core.Native.ObjectC
open Reference
open C.Objects (Inputs Command execText)
open ScalarC (Homes)
variable {h : Homes} {env : Inputs Value} {slots : Slots} {m : Memory}

theorem execute (inputs : Operands h env slots m op) (ready : Inspectable op)
    (selected : expected h op yes no whole = some cmd) :
    Paired policy h yes no slots m op (cmd.exec env m.regions) := by
  cases inputs with
  | fill ref input =>
    obtain ⟨a,at_,val⟩ := Option.bind_eq_some.mp input
    obtain ⟨d,place,step⟩ := Option.bind_eq_some.mp selected
    simp [at_] at step
    cases step
    exact fill place ref val
  | window src start length _ aligned address =>
    obtain ⟨a,home,view⟩ := Option.bind_eq_some.mp src.native
    obtain ⟨o,left,off⟩ := Option.bind_eq_some.mp start.native
    obtain ⟨n,right,len⟩ := Option.bind_eq_some.mp length.native
    obtain ⟨d,place,step⟩ := Option.bind_eq_some.mp selected
    simp [home,left,right] at step
    cases step
    simp only [Command.exec,view,off,len,bind,Option.bind]
    exact window place src.descriptor start.word length.word ready address aligned
  | project src index extent =>
    obtain ⟨a,home,view⟩ := Option.bind_eq_some.mp src.native
    obtain ⟨i,at_,idx⟩ := Option.bind_eq_some.mp index.native
    simp only [expected,home,at_,bind,Option.bind] at selected
    obtain ⟨d,place,step⟩ := Option.bind_eq_some.mp selected
    cases step
    simp only [Command.exec,view,idx,bind,Option.bind]
    exact project place ready.1 ready.2 extent src.descriptor index.word
  | read src index extent =>
    obtain ⟨a,home,view⟩ := Option.bind_eq_some.mp src.native
    obtain ⟨i,at_,idx⟩ := Option.bind_eq_some.mp index.native
    simp only [expected,home,at_,bind,Option.bind] at selected
    obtain ⟨d,place,step⟩ := Option.bind_eq_some.mp selected
    cases step
    simp only [Command.exec,view,idx,bind,Option.bind]
    exact read place ready extent src.descriptor index.word
  | write dst index extent source =>
    obtain ⟨a,home,view⟩ := Option.bind_eq_some.mp dst.native
    obtain ⟨i,at_,idx⟩ := Option.bind_eq_some.mp index.native
    simp only [expected,home,at_,bind,Option.bind] at selected
    obtain ⟨d,place,step⟩ := Option.bind_eq_some.mp selected
    cases step
    simp only [Command.exec,view,idx,bind,Option.bind]
    exact write ready extent dst.descriptor index.word (fun ok => source _ ok place)

/-- Execute the actual source through tokenization, parsing, typed
    resolution and the C object evaluator. Initial operand and
    allocation witnesses suffice to derive both executions. -/
theorem Certificate.exec (c : Certificate e op yes no text) (inputs : Operands (ScalarC.homes e) env slots m op) :
    Paired policy (ScalarC.homes e) yes no slots m op (execText c.ctx text env m.regions) := by
  rw [execText,c.recovered]
  exact execute inputs c.format c.agrees

theorem Paired.reference {policy : RunPolicy} (agree : Paired policy h yes no slots m op c)
    (ref : runOp policy slots m (.object op) = .ok effect) :
    ∃ result, c = some result ∧ Matches h yes no slots m op effect result := by
  obtain ⟨x,y,ran,c,match_⟩ := agree
  cases Except.ok.inj (ref.symm.trans ran)
  exact ⟨y,c,match_⟩

theorem Paired.native {policy : RunPolicy} (agree : Paired policy h yes no slots m op c) (code : c = some result) :
    ∃ effect, runOp policy slots m (.object op) = .ok effect ∧ Matches h yes no slots m op effect result := by
  obtain ⟨x,y,ran,c,match_⟩ := agree
  cases Option.some.inj (code.symm.trans c)
  exact ⟨x,ran,match_⟩

/-- An object instruction uses the same renderer under ordinary,
    guarded, and specialized worker selections. -/
theorem instruction : Instructions.emitOp e plans pc (.object op) y n body gate fp fit = Object.render e pc op y n := rfl

theorem Emission.statement (em : Emission e pc op y n) :
    ∃ stmt, Instructions.emitOp e plans pc (.object op) y n body gate fp fit = .ok stmt ∧
      C.Statement.renderLines [stmt] = em.text := by
  obtain ⟨stmt,issued,rendered⟩ := Result.bind_ok em.issued
  exact ⟨stmt,issued,Except.ok.inj rendered⟩

/-- Both continuations, the complete byte store, and the assignment
    to the selected C lvalue agree with the corresponding reference
    operation. The physical premise binds the incoming values only. -/
theorem Emission.exec (em : Emission e pc op y n) (inputs : Operands (ScalarC.homes e) env slots m op) :
    Paired policy (ScalarC.homes e) (C.label y) (C.label n) slots m op
      (execText em.certificate.ctx em.text env m.regions) := em.certificate.exec inputs

end Vive.Core.Native.ObjectC
