-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Propagation.Outputs
import ViveProofs.Ownership.Termination.Propagation.Owners
import ViveProofs.Ownership.Termination.Propagation.CellWrites
import ViveProofs.Ownership.Termination.Propagation.Dense
import ViveProofs.Ownership.Termination.Propagation.Masks
import ViveProofs.Ownership.Termination.Propagation.Search

/-!
# Supplied worker normalization by value propagation

The checker accepts every input at the selected physical
arity. Its theorem quantifies over arbitrary initial memory,
host state, execution policy and native reply relations.
-/
namespace ViveProofs.Ownership.Termination.Propagation
open Vive.Core Reference

def builtin : Reader := fun s op =>
  scalar s op <|> fresh s op <|> records s op <|> lengths s op <|> cellWrites s op <|> sparse s op <|> owners s op <|> masks s op <|> outputs s op <|> dense s op

def prove (g : Checked) (name : String) (width : Nat) := check g name width builtin 1024 100000

end ViveProofs.Ownership.Termination.Propagation
