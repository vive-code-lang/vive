-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Syntax
import Vive.C.Resources.Registry

/-! Read complete product and variant typedefs, including when a
declaration section also contains their drop helpers. -/
namespace Vive.C.Mapped.Body

private def shape : String × Resources.Layout → Option (String × RecordShape String)
  | (name,.product fields) => some (name,.fields fields)
  | (name,.tagged "uint8_t" arms) => some (name,.arms (arms.map List.length) arms.flatten)
  | _ => none

def typedefs (text : String) :=
  (Resources.definitions (Resources.locate [text])).filterMap (fun (name,_,l) => shape (name,l))

def products (ds : List String) : Products := ⟨ds,ds.flatMap typedefs⟩

theorem declared (hit : (alias,k) ∈ (products texts).entries) :
    ∃ text ∈ texts, (alias,k) ∈ typedefs text := List.mem_flatMap.mp hit

end Vive.C.Mapped.Body
