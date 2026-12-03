-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Dedup.Compact.Reader

/-! The public adapter returns Done after the selected compacting
    pass. Its sole live input owner remains in the same argument slot. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Dedup
open Adapter

private def env (x : Sample (fun _ : Request => ()) s) : Env Empty Bool where
  scalar n := nomatch n
  object done := if done then (result x.val.vec).owner else x.val.vec.owner
  policy := x.val.policy
  memory _ := x.val.mem
  units := x.val.vec.len

private def input : Template Empty Bool := #[.object false]
private def summary (c : Compact.Certificate p proc) : Summary (env (s := s)) p (entry env proc input) m :=
  ⟨true,#[.object true],m,c.cost,false,fun x => c.compacts x.val,by intro h; contradiction⟩

private def cases_ [DecidableEq Instr] (p : Checked) : Cases spec Unit Empty Bool p where
  all := [()]
  covers _ := List.mem_cons_self
  classify _ := ()
  world _ := env
  pattern _ := ⟨#[.object false,.vacant,.vacant],true,#[.object true,.word (.lit 0),.word (.lit 0)],0⟩
  meaning _ _ := rfl
  reader _ := {worker := fun proc f _ => do
    if h : f = input then
      let c ← Compact.certify? p proc
      return h ▸ summary c
    none}

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) : Option (Certificate p proc) :=
  Mutation.certify? (cases_ p) proc .zero

end Dedup

end Vive.Core.Reference.Library.WordVector
