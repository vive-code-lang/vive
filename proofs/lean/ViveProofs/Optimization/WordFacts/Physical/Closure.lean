-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Physical.Backward

namespace ViveProofs.Optimization.WordFacts.Physical
open Vive.Core SSA SSA.WordFacts

def queries (c : Context) (plan : CallFrame.Plan) : Backward Need where
  pc := Need.pc
  describe := fun d => reprStr d.claim
  initial := Starts c
  edge := Explains c plan
  base := start c
  prior := explain c plan
  weaken := fun h sub _ _ has => h _ _ (has.weaken sub)

abbrev From (plan : CallFrame.Plan) (path : Paths c) := (queries c plan).From path

structure Identity (c : Context) (plan : CallFrame.Plan) (extras : Nat → List Need := fun _ => []) where
  path : Paths c
  needs : List Need
  roots : ∀ pc ∈ path.live, ∀ d ∈ requests c.p.graph pc, ¬automatic c d → d ∈ needs
  extra : ∀ pc ∈ path.live, ∀ d ∈ extras pc, d ∈ needs
  from_ : ∀ d ∈ needs, From plan path d needs

/-- The physical frame stores only the identities used by its SSA instructions.
Follow each needed key backward to a constant, an input, or a defining write,
translating it at every join along the way. -/
def inspect (plan : CallFrame.Plan) (c : Context) (extras : Nat → List Need := fun _ => []) : Except String (Identity c plan extras) := do
  let path ← paths c
  let roots := path.live.flatMap fun pc => (requests c.p.graph pc).filter (!automatic c ·) ++ extras pc
  let closed ← (queries c plan).close path roots
  return {
    path, needs := closed.needs
    roots := fun pc at_ d need keep => closed.contains d (List.mem_flatMap.mpr
      ⟨pc,at_,List.mem_append_left _ (List.mem_filter.mpr ⟨need,by simpa using keep⟩)⟩)
    extra := fun pc at_ d need => closed.contains d (List.mem_flatMap.mpr ⟨pc,at_,List.mem_append_right _ need⟩)
    from_ := closed.from_ }

end ViveProofs.Optimization.WordFacts.Physical
