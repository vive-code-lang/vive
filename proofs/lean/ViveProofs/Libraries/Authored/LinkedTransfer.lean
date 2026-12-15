-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Certificate
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.Collection.Methods.Linked
import Vive.Core.Reference.Library.Collection.Linked.Rejoin

/-! The actual split and append compose under the same policy.
    A successful split leaves enough capacity in one original
    arena to rejoin without a further allocation. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core Reference.Library.Collection

namespace Linked
open Reference.Library.Collection.Linked
variable {lib : Inventory files}
structure Division (lib : Inventory files) (ty : Ty) where
  append : Worker lib "list_append" [ty] (.ofCounted Methods.Linked.append)
  cut : Worker lib "list_split_off" [ty] (.ofCounted Methods.Linked.cut)
def division (lib : Inventory files) (ty : Ty) : Result (Division lib ty) := do
  return ⟨← Worker.read lib _ [ty] _,← Worker.read lib _ [ty] _⟩
theorem Division.roundTrip (w : Division lib ty) (s : Split.Request) (success : Split.accepted s) :
    let p := Split.result s
    let done := Append.result p
    w.cut.runs (Split.spec s) ∧ (Split.spec s).out=Split.out s p ∧
      p.src.contents=s.src.contents.take s.cut.toNat ∧ p.dst.contents=s.src.contents.drop s.cut.toNat ∧
      (Split.spec s).final=p.src.mem ∧ p.src.policy=s.src.policy ∧
      w.append.runs (Append.spec p) ∧ (Append.spec p).ok ∧
      done.src.contents=s.src.contents ∧ done.dst.contents=[] ∧ (Append.spec p).final=(Split.spec s).final := by
  have h : Split.inside s := of_decide_eq_true (Bool.and_eq_true_iff.mp success).1
  obtain ⟨a,b⟩ := Split.parts s h
  obtain ⟨frame,mem⟩ := Split.frame s success
  obtain ⟨ok,left,right,final⟩ := Split.rejoins s h
  exact ⟨w.cut.executes s,frame,a,b,mem,Split.policy _,w.append.executes _,ok,left,right,
    final.trans ((Split.memory _).symm.trans mem.symm)⟩
end Linked

end ViveProofs.Libraries.Authored
