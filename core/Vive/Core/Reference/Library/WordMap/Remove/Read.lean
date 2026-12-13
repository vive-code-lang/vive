-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Remove.Reader
import Vive.Core.Reference.Library.Adapter.Cases

/-! Removal borrows the query and returns the resident pair through
    two fresh slots. Value-only removal projects away the stored key. -/
namespace Vive.Core.Reference.Library.WordMap.Remove

open Adapter

def spec (words : Bool) (x : Borrow.Request) : Call :=
  ⟨args (x.contents words) x.table x.key,x.mem,x.policy,x.table.width,(x.table.get x.key).isSome,output (x.contents words) x.table x.key,x.mem⟩

private def pattern (words s : Bool) : Pattern Mark Part :=
  let input := #[map false,keyRef,.vacant,.vacant]
  let out := if s then #[map s,keyRef,reg .key,(payload words).symbol] else input
  ⟨input,s,out,0⟩

def paths [DecidableEq Instr] (words : Bool) (p : Checked) : Family (spec words) Bool Mark Part p where
  all := [false,true]
  covers := by intro b; cases b <;> decide
  input := Sample
  request _ x := x.toRequest
  complete x := ⟨_,Sample.of x,rfl⟩
  world _ := env words
  pattern := pattern words
  meaning s x := by
    simp only [spec,output,←physical (words:=words) x,x.lookup]
    cases words <;> cases s <;> rfl
  reader := reader p words

end Vive.Core.Reference.Library.WordMap.Remove
