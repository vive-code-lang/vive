-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Libraries.Report
import Vive.Core.Reference.Library.WordVector.Methods
import Vive.Core.Reference.Library.ByteCopy.Methods
import Vive.Core.Reference.Library.WordVector.Indexed
import Vive.Core.Reference.Library.Collection.Dense.Methods
import Vive.Core.Reference.Library.Collection.Methods.Capacity
import Vive.Core.Reference.Library.Collection.Methods.Storage
import Vive.Core.Reference.Library.VectorDrain.Methods
import Vive.Core.Reference.Library.VectorInto.Methods

namespace Vive.Compiler.Coverage.Libraries
open Core Reference.Library

private def anchor : String → String
  | "vector_init" | "vector_len" | "vector_push" | "vector_push_reserved" | "vector_pop"
  | "vector_reserve" | "vector_reserve_exact" | "vector_shrink_to" | "vector_shrink_to_fit"
  | "vector_drop" | "vector_release_empty" | "vector_append" | "vector_split_off" => "S-LIBRARY-023"
  | "vector_capacity" => "S-LIBRARY-025"
  | "vector_get" | "vector_copy_at" => "S-LIBRARY-026"
  | "vector_is_empty" | "vector_compare_at" => "S-LIBRARY-027"
  | "vector_insert" | "vector_insert_reserved" | "vector_remove" | "vector_swap_remove" => "S-LIBRARY-028"
  | "vector_replace" | "vector_exchange" => "S-LIBRARY-031"
  | "vector_swap" | "vector_clear" | "vector_truncate" => "S-LIBRARY-039"
  | "vector_iter" | "vector_iter_clone" | "vector_iter_len" | "vector_iter_next" | "vector_iter_next_back"
  | "vector_into_slice" | "vector_drain_slice" => "S-LOAN-003"
  | _ => "VC-007"

private def vectorMethod (proc : CheckedProc) : Adapter.Raw.Registry
  | "vector_from_slice",[_] => some (Collection.Cloning.Repeat.method proc)
  | "vector_compare_at",[.word] => some WordVector.Indexed.method
  | "vector_init",[_] => some (WordVector.Methods.initAt (proc.decl.args.head?.any (·.live)))
  | name,types =>
    [WordVector.Methods.get,Collection.Dense.Methods.registry,VectorInto.Methods.registry,
     VectorDrain.Methods.registry,Collection.Methods.Windows.registry,Collection.Methods.Capacity.registry,
     Collection.Methods.Storage.registry,ByteCopy.Methods.registry].findSome? (fun get => get name types)

def vectorCaller? (p : Checked) (proc : CheckedProc) (name : String) (types : List Ty) : Option JsonOutput.Value := do
  if !name.startsWith "vector_" then none else
    let some rule := vectorMethod proc name types | none
    return operation (anchor name) ("vector." ++ name.drop 7) (← method? p proc rule)

end Vive.Compiler.Coverage.Libraries
