-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Owners.Model

/-! A known initializer in an overwritten allocation is established
by an actual indexed write. A zeroed allocation has every word
initialized when published. -/
namespace Vive.Core.Native.MappedC.Owners

open Vive.C.Mapped.Owners (Data Flavor)

structure Contents where
  count : Nat
  all : Bool
  filled : List Nat
  deriving Repr, DecidableEq, Inhabited

def Contents.new (flavor : Flavor) (n : Nat) : Contents := ⟨n,flavor == .zeroed,[]⟩
def Contents.store (p : Contents) (i : Nat) : Contents := {p with filled := i :: p.filled}
def Contents.knows (p : Contents) (i : Nat) := p.all || p.filled.contains i

structure Contents.Supplied (p : Contents) (data : Data) (words : Array UInt64) : Prop where
  physical : data.size = p.count
  logical : words.size = p.count
  reads : ∀ i, p.knows i → data[i]? = words[i]?.map some

end Vive.Core.Native.MappedC.Owners
