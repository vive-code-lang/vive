-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Checksum.Operations
import Vive.Core.Reference.Library.Adapter.Structure

/-! The local reader checks both loop tests, the increment,
    and the multiply-add that incorporates a collected job. -/
namespace Vive.Core.Reference.Library.TaskGroup.Checksum

open Adapter (Reader Comparison Calculation Number)
abbrev Num := Number Label

private def compare (phase : Phase) (f : IR.Cmp) (a b : Num) : Option (Comparison (env (b := phase)) f a b) :=
  match phase,f,a,b with
  | .more,.lt,.ref .index,.ref .count => some ⟨true,fun s => decide_eq_true s.lt⟩
  | .done,.lt,.ref .index,.ref .count => some ⟨false,fun s => by
      change decide (s.i.toUInt64 < s.x.count) = false
      rw [s.last]; simp⟩
  | _,_,_,_ => none

private def calculate (f : IR.Bin) (a b : Num) : Option (Calculation (env (b := phase)) f a b) :=
  match f,a,b with
  | .add,.ref .index,.lit v =>
    if h : v = 1 then some ⟨.ref .next,fun s => by rw [h]; exact (UInt64.ofNat_add _ _).symm⟩ else none
  | .mul,.ref .val,.ref .next => some ⟨.ref .weighted,fun _ => rfl⟩
  | .add,.ref .acc,.ref .weighted => some ⟨.ref .plus,fun _ => rfl⟩
  | _,_,_ => none

def reader (p : Checked) (phase : Phase) : Reader (env (b := phase)) p where
  compare := compare phase
  calculate := calculate
  primitive := fun op s k => effects phase op s k <|> Adapter.structured? parameters op s k

end Vive.Core.Reference.Library.TaskGroup.Checksum
