-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Clear.Reader

/-! The raw Core signature and its ordinary exit frames. -/
namespace Vive.Core.Reference.Library.WordSet.Clear

namespace Provider
open Adapter

def spec (x : Request) : Call :=
  ⟨#[some x.t.owner],x.mem,x.policy,x.t.cap,true,#[some (table x.t).owner],x.mem⟩
def pat (b : Bool) : Pattern Mark Part := ⟨#[old.symbol],true,#[(cleared b).symbol],0⟩
private theorem meaning (b) (x : Input b) : (pat b).eval (world b x)=spec x.val := by
  rw [spec,←value x]; rfl
def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Implementation spec p q) :=
  Cases.certify? (spec:=spec) {Clear.paths p with pattern:=pat,meaning:=meaning} q

end Provider

end Vive.Core.Reference.Library.WordSet.Clear
