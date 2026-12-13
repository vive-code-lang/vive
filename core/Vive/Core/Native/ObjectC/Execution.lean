-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Writing
import Vive.Core.Native.ObjectC.Opening

namespace Vive.Core.Native.ObjectC
open Reference
open C.Objects (Inputs Command)
open ScalarC (Homes)
variable {h : Homes} {env : Inputs Value} {slots : Slots} {m : Memory}

theorem execute (inputs : Operands h env slots m op) (ready : Inspectable op)
    (selected : expected h op yes no whole = some cmd) :
    Paired policy h yes no slots m op (cmd.exec env m.regions) := by
  cases inputs with
  | whole ref input source =>
    obtain ⟨a,at_,val⟩ := Option.bind_eq_some.mp input
    obtain ⟨d,place,step⟩ := Option.bind_eq_some.mp selected
    simp [at_] at step
    cases step
    refine ⟨_,_,?_,?_,.publish place (.whole source)⟩
    · simp [runOp,objectOp,ref,ObjectOp.destination,bind,Except.bind,pure,Except.pure]
    · simp [Command.exec,val]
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

end Vive.Core.Native.ObjectC
