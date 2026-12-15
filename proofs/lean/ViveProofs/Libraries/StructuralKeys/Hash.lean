-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Fold

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

namespace Fold

def pipeline (fold : String) : List Instr :=
  let mix := Vive.Compiler.Correspondence.Traversal.finish
  [.step (.set 1 (.lit seed)) 1 1,.step (.call fold [] [0,1] []) 2 2] ++
    mix.zipIdx.map (fun (op,i) => .step op (i+3) (i+3)) ++ [.ret true]

theorem hashing (fold : Target p) (walk : Folding p fold.proc k)
    (body : Body q (pipeline fold.name) 1) : Hashing p q k := by
  intro pol m x valid state
  obtain ⟨_,middle⟩ := walk pol m x valid seed
  apply runs
  refine Produces.start body (n := 3) (s := bank x state) ?_ rfl
  refine At.write (body.site 0) 1 seed rfl ?_
  refine At.call fold (body.site 1) (fun _ => bank x (k.fold x seed)) middle rfl (restore_set rfl) ?_
  iterate 8 refine binary (body.site _) _ _ rfl rfl ?_
  exact At.finish (body.site 10) (single x (k.hash x)) rfl ⟨rfl,rfl,rfl⟩

end Fold

end ViveProofs.Libraries.StructuralKeys
