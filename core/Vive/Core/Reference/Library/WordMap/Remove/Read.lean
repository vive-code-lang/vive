-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Remove.Reader
import Vive.Core.Reference.Library.Adapter.Cases

/-! Removal borrows the query and returns the resident pair through
    two fresh slots. Value-only removal projects away the stored key. -/
namespace Vive.Core.Reference.Library.WordMap.Remove

open Adapter

def spec (x : Borrow.Request) : Call :=
  ⟨args x.read x.table x.key,x.mem,x.policy,x.table.width,(x.table.get x.key).isSome,output x.read x.table x.key,x.mem⟩

private def pattern (s : Bool) : Pattern Mark Part :=
  let input := #[map false,keyRef,.vacant,.vacant]
  let out := if s then #[map s,keyRef,reg .key,cargo] else input
  ⟨input,s,out,0⟩

def paths [DecidableEq Instr] (p : Checked) : Family spec Bool Mark Part p where
  all := [false,true]
  covers := by intro b; cases b <;> decide
  input := Sample
  request _ x := x.toRequest
  complete x := ⟨_,Sample.of x,rfl⟩
  world _ := env
  pattern := pattern
  meaning s x := by
    simp only [spec,output,←physical x,x.lookup]
    cases s <;> rfl
  reader := reader p

end Vive.Core.Reference.Library.WordMap.Remove
