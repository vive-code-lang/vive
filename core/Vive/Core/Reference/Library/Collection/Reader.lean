-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Packed.Reader
import Vive.Core.Reference.Library.Collection.Octet
import Vive.Core.Reference.Library.Collection.Octets.Range
import Vive.Core.Reference.Library.Collection.Project
import Vive.Core.Reference.Library.Collection.Arithmetic
import Vive.Core.Reference.Library.Collection.Release
import Vive.Core.Reference.Library.Collection.Allocation.Create
import Vive.Core.Reference.Library.Collection.Allocation.Resize
import Vive.Core.Reference.Library.Collection.Mutation.Reader

/-! The reader validates every result of a declarative collection
    contract by symbolically following the selected graph. -/
namespace Vive.Core.Reference.Library.Collection

variable {c : Contract}
open Adapter (Formula)

private def compare (b : Branch c) (op : IR.Cmp) (x y : Adapter.Number Scalar) :
    Option (Adapter.Comparison (world b) op x y) := do
  let ⟨ok,h⟩ ← ask b (.cmp op (Formula.get x) (Formula.get y))
  return ⟨ok,fun r => by rw [number,number]; exact h r⟩
private theorem bitsValue (x : Given (c:=c) b) (v : Scalar) :
    (world b x).number v.asNumber = evaluate x.val v := by cases v <;> rfl
private def calculate (b : Branch c) (op : IR.Bin) (x y : Adapter.Number Scalar) :
    Option (Adapter.Calculation (world b) op x y) :=
  some ⟨(Formula.binary op (Formula.get x) (Formula.get y)).asNumber,fun r => by
    rw [bitsValue,number,number]; exact (Formula.evalWith_binary ..).symm⟩

def acquire? (b : Branch c) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (world b) op f m) :=
  match op with
  | .alloc j a => Issue.create? b .owner j a f m
  | .init j a => Issue.create? b .buffer j a f m
  | .sinit j a => Issue.create? b .sparse j a f m
  | .reserve i a => Issue.reserve? b i a f m
  | .shrinkTo i a => Issue.shrink? b i a f m
  | _ => none

def reader (p : Checked) (b : Branch c) : Adapter.Reader (world b) p where
  compare := compare b
  calculate := calculate b
  primitive op f m := measure? b op f m <|> Octets.effect? b op f m <|> access? b op f m <|> release? b op f m <|>
    Packed.effect? b op f m <|> Octet.effect? b op f m <|> Arithmetic.effect? b op f m <|> Load.effect? b op f m <|> Project.effect? b op f m <|>
    acquire? b op f m <|> Mutation.effect? b op f m <|> Adapter.structured? (symbols b) op f m

def Contract.paths (c : Contract) (p : Checked) : Adapter.Cases c.spec (Branch c) Scalar Term p where
  all := c.result.leaves.attach
  covers := by intro i; simp
  classify := classify c
  world := world
  pattern k := c.pattern k.out
  meaning _ x := meaning x
  reader := reader p

def Contract.certify? (c : Contract) (p : Checked) (proc : CheckedProc) := (c.paths p).certify? proc

end Vive.Core.Reference.Library.Collection
