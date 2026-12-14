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
  | "vector_get" | "vector_copy_at" | "slice_get" => "S-LIBRARY-026"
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

def sequenceCaller? (p : Checked) (proc : CheckedProc) (name : String) (types : List Ty) : Option JsonOutput.Value := do
  let vector := name.startsWith "vector_"
  guard (vector || name.startsWith "slice_")
  let (family,lookup) := if vector then ("vector.",vectorMethod proc) else ("slice.",Collection.Methods.Windows.registry)
  let some rule := lookup name types | none
  return operation (anchor name) (family ++ name.drop family.length) (← method? p proc rule)

private def shared : Ty → Option (String × Ty × {s // Collection.Laws.dense s})
  | .slice t => some ("slice.",t,⟨Collection.Sequence.view,by trivial⟩)
  | .ref (.buf t) => some ("vector.",t,⟨Collection.Sequence.buffer,by trivial⟩)
  | _ => none

/-- Direct syntax needs no named callee. The signature selects the
    candidate, then the reader proves the result on both exits. -/
def indexedRead? (p : Checked) (proc : CheckedProc) : Option JsonOutput.Value := do
  let (src,true)::(Ty.word,true)::results := proc.decl.args.map (fun x => (x.ty,x.live)) | none
  let (family,t,s) ← shared src
  let claim (op : String) (rule : Adapter.Raw.Contract) :=
    (method? p proc rule).map (operation "S-LIBRARY-026" (family ++ op))
  let tagged (format : Collection.Dense.Edit.Format) := claim "get" (Collection.Methods.Windows.tagged s.val s.property (t == .word) format)
  match results with
  | [(dst,false)] =>
    if dst == .ref t then claim "get" (Collection.Methods.Windows.get s.val s.property)
    else if dst == t then claim "copy_at" (Collection.Methods.Windows.copyAt s.val s.property (t == .word))
    else if let .named .. := dst then Collection.Dense.Edit.Format.sums.findSome? tagged else none
  | [(.word,false),(.word,false)] => if t == .word then tagged .pair else none
  | _ => none

end Vive.Compiler.Coverage.Libraries
