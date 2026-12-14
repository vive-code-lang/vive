-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Initializer
import Vive.Core.Reference.Library.WordMap.Init.Read
import Vive.Core.Reference.Library.Adapter.Projection

namespace Vive.Core.Reference.Library.BytePool
open Adapter Adapter.Raw

private def stores (table : Bool) : Initializer.Item :=
  let pool := Payload.tuple [.atom .buffer,.atom .buffer]
  let index := Payload.tuple [.atom .slots,.word (.lit 18446744073709551615)]
  if table then .tuple [index,pool] else pool

def New.spec (table : Bool) := Initializer.spec (stores table)

namespace Create
variable [DecidableEq Instr]

def empty (table : Bool) := rule "Vive.Core.Reference.Library.BytePool.New.spec"
  "A vacant result place"
  (if table then "Creates an empty index and byte pool" else "Creates an empty byte arena and ordered row storage")
  "Always succeeds" "Requests no backing allocation" "constant"
  (New.spec table) (Initializer.certify? (stores table))

def index := project
  ⟨"Vive.Core.Reference.Library.WordMap.Init.spec","Any reserve word",
   "Creates an empty ordinal index at the least legal width with sufficient usable capacity",
   "Refuses unrepresentable capacity or denied allocation","Retains the reserve and records any allocation request","constant"⟩
  (packed [some 0,none] 1) WordMap.Init.spec WordMap.Init.paths

def get : Registry
  | "byte_table_new",[_] => some (empty true)
  | "byte_pool_new",[_] => some (empty false)
  | "byte_pool_index",[_] | "byte_index_init",[_] => some index
  | _,_ => none

end Create
end Vive.Core.Reference.Library.BytePool
