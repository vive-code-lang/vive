-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Cases

/-! A functional contract with an instruction bound. A reader accepts
    a procedure only by proving the return for every input in the model. -/
namespace Vive.Core.Reference.Library.Adapter.Raw

structure Meaning where
  model : String
  input : String
  success : String
  refusal : String
  frame : String
  unit : String

structure Contract where
  meaning : Meaning
  Input : Type
  spec : Input → Call
  read? : (p : Checked) → (proc : CheckedProc) → Option (Implementation spec p proc)

def rule {I : Type} (name input success refusal frame unit : String) (spec : I → Call)
    (read? : (p : Checked) → (proc : CheckedProc) → Option (Implementation spec p proc)) : Contract :=
  ⟨⟨name,input,success,refusal,frame,unit⟩,I,spec,read?⟩

abbrev Registry := (name : String) → (types : List Ty) → Option Contract

end Vive.Core.Reference.Library.Adapter.Raw
