-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Init.Reader

/-! The raw Core signature and its ordinary exit frames. -/
namespace Vive.Core.Reference.Library.WordSet.Init

namespace Provider
open Adapter

def spec (x : Request) : Call :=
  let t := if x.ok then some x.table.owner else none
  ⟨#[none,word x.need],x.mem,x.policy,0,x.ok,#[t,word x.need],x.final⟩
def pat (s : Status) : Pattern Mark Part :=
  let b := s.1 && s.2
  ⟨#[.vacant,reg .need],b,#[if b then owner.symbol else .vacant,reg .need],if s.1 then 1 else 0⟩
private theorem meaning (s) (x : Group s) : (pat s).eval (world s x)=spec x.val := by
  simp only [spec,Request.ok,Request.final,plan x,made x]
  obtain ⟨a,b⟩ := s; cases a <;> cases b <;> rfl
def certify? (p : Checked) (q : CheckedProc) : Option (Implementation spec p q) :=
  Cases.certify? (spec:=spec) {Init.paths p with pattern := pat,meaning := meaning} q

end Provider

end Vive.Core.Reference.Library.WordSet.Init
