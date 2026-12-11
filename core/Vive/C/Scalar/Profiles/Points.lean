-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Worker.LabelIndex
import Vive.Certification.Traversal

/-! Check every fetched C block against the ordinary block named
    by its proposed control coordinate. -/
namespace Vive.C.Scalar.Profiles

abbrev Rule := String → Block → Block → Prop
abbrev Reader (rule : Rule) := (pc : String) → (b d : Block) → Option (PLift (rule pc b d))
abbrev At (c : Worker) (label : String → String) (rule : Rule) (pc : String) (b : Block) :=
  ∃ dst, c.fetch (label pc) = some dst ∧ rule pc b dst

def points (h c : Worker) (label : String → String) (why : String) (read : Reader rule) :
    Except String (PLift (∀ pc b, h.fetch pc = some b → At c label rule pc b)) := do
  -- For a short projection, there are too few lookups to amortize hashing the ordinary worker.
  let labels : c.LabelIndex := if h.blocks[32]?.isNone then ⟨c.fetch,rfl⟩ else c.labelIndex
  let all ← Certification.all (P := fun row : String × Block => At c label rule row.1 row.2) (fun (pc,b) => do
    let some ⟨dst,hit⟩ := labels.read (label pc) | throw s!"{c.name}:{pc}: missing ordinary block"
    let some r := read pc b dst | throw s!"{c.name}:{pc}: {why}"
    return ⟨⟨dst,hit,r.down⟩⟩) h.blocks
  return ⟨by
    intro pc b got
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp got
    exact all.down (pc,b) (by simp [eq])⟩

end Vive.C.Scalar.Profiles
