-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Ambient.Frame
import Vive.C.Views.Foreign.Program

/-! A byte worker can call an external provider or a complete
    numerical handler. Both can observe and update the same
    environment. The handler runs the numerical operations read
    from its actual definition, including its refusal checks. -/
namespace Vive.C.Views.Ambient
open Floating.Ambient (Handler)
open Scalar (Store)

inductive Input
  | external (data : Foreign.Input)
  | numeric (handler : Handler) (args : Store)

inductive Output
  | external (data : Foreign.Output)
  | numeric (ok : Bool) (after : Store)

structure Services (σ : Type) where
  numeric : IEEE.Ambient.Formula.Host σ
  external : Foreign.Host σ

def Services.host (env : Services σ) : Scalar.Foreign.Host σ Input Output
  | sym,.external args,st,.external reply,final => env.external sym args st reply final
  | _,.numeric a args,st,.numeric ok store,final => a.Run env.numeric args st ok store final
  | _,_,_,_,_ => False

abbrev Query := Scalar.Foreign.Query Program.Next Input Output
abbrev Effect := Scalar.Foreign.BlockEffect Program.Next Input Output

def provider : Foreign.Effect → Effect
  | .pure dst => .pure dst
  | .query q => .query ⟨q.symbol,.external q.arguments,fun r => match r with
      | .external reply => q.resume reply
      | .numeric .. => .undefined⟩

end Vive.C.Views.Ambient
