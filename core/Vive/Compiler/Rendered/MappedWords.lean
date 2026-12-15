-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Context
import Vive.C.Mapped.Worker.Words
import Vive.Compiler.ValueABI.Rendered

/-! A public word wrapper and a worker whose private slots can
    contain aggregates or resources. Public arguments and staged
    results occupy the required positions in the declared frame. -/
namespace Vive.Compiler.Rendered.MappedWords
open Core.Native.MappedC.Bodies (Context inputs results)
open C.Scalar (TupleAdapter)
open ValueABI (WordFrame)

def Transfers (w : Context) (n k : Nat) :=
  (∀ p ∈ inputs w.proc, p.1 < n ∧ p.2 = .word) ∧
  (∀ i ∈ List.range k, (n+i,.word) ∈ results w.proc true)

instance : Decidable (Transfers w n k) := by unfold Transfers; infer_instance

def Form (w : Context) (a : TupleAdapter) (n k : Nat) :=
  C.Mapped.Words.calls a w.worker ∧ WordFrame w.proc.decl n k false ∧ Transfers w n k

instance : Decidable (Form w a n k) := by unfold Form; infer_instance

end Vive.Compiler.Rendered.MappedWords
