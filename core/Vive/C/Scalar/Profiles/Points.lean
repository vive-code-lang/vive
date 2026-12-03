-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Worker.Body

/-! Check every fetched C block against the ordinary block named
    by its proposed control coordinate. -/
namespace Vive.C.Scalar.Profiles

abbrev Rule := String → Block → Block → Prop
abbrev Reader (rule : Rule) := (pc : String) → (b d : Block) → Option (PLift (rule pc b d))
abbrev At (c : Worker) (label : String → String) (rule : Rule) (pc : String) (b : Block) :=
  ∃ dst, c.fetch (label pc) = some dst ∧ rule pc b dst

private def each (c : Worker) (label : String → String) (why : String) (read : Reader rule) :
    (bs : List (String × Block)) → Except String (PLift (∀ x ∈ bs, At c label rule x.1 x.2))
  | [] => .ok ⟨by simp⟩
  | (pc,b)::xs => do
    match hit : c.fetch (label pc) with
    | none => throw s!"{c.name}:{pc}: missing ordinary block"
    | some dst =>
      let some r := read pc b dst | throw s!"{c.name}:{pc}: {why}"
      let rest ← each c label why read xs
      return ⟨List.forall_mem_cons.mpr ⟨⟨dst,hit,r.down⟩,rest.down⟩⟩

def points (h c : Worker) (label : String → String) (why : String) (read : Reader rule) :
    Except String (PLift (∀ pc b, h.fetch pc = some b → At c label rule pc b)) := do
  let all ← each c label why read h.blocks
  return ⟨by
    intro pc b got
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp got
    exact all.down (pc,b) (by simp [eq])⟩

end Vive.C.Scalar.Profiles
