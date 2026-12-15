-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Keys.Kind

/-! Checked instruction layouts for derived scalar hashes and the
    finalizer shared with the structural key library. -/
namespace Vive.Core.Keys

def hashFinish (dst tmp : Nat) : List Op :=
  let shift := fun n => [Op.bin .shr tmp (.reg dst) (.lit n),Op.bin .xor dst (.reg dst) (.reg tmp)]
  let mul := fun n => [Op.bin .mul dst (.reg dst) (.lit n)]
  shift 30 ++ mul 13787848793156543929 ++ shift 27 ++ mul 10723151780598845931 ++ shift 31

/-- Project a borrowed key before folding its bits. Only a complete hash
    starts with the seed and applies the finalizer. -/
def integerHash (kind : Kind) (r : IntRep) (word : Bool) : List Op :=
  let direct := kind == .hash
  let folding := kind == .foldRef
  let key := if direct then 0 else 2
  let tmp := if direct || word then 2 else 3
  let load := if direct then [] else [Op.scalar key (.project 0 ⟨true,[]⟩)]
  let bits := if word then [] else [Op.scalar tmp (.integer ⟨.bits,r,.word⟩ (.reg key) (.lit 0))]
  let state := if folding then .reg 1 else .lit 14695981039346656037
  load ++ bits ++ [.bin .xor 1 state (.reg (if word then key else tmp)),.bin .mul 1 (.reg 1) (.lit 1099511628211)] ++
    if folding then [] else hashFinish 1 tmp

end Vive.Core.Keys
