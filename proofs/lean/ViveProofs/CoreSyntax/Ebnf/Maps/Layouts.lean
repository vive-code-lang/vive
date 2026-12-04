-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Maps.Operand
import ViveProofs.CoreSyntax.Ebnf.Framed

/-! Each physical tag:layout contributes the three terminals of
    one layout-entry to a complete storage-layouts derivation. -/
namespace ViveProofs.CoreSyntax.Ebnf.Maps
open Physical.Maps (DeclaredSet Element)
open Grammar.Rule (ref)
open Vive.Core (LayoutSet)

private theorem entries (r : Rules g) (items : Types.Each Element xs ys) : Written g (.many item) xs := by
  induction items with
  | nil => exact Written.nil
  | cons h _ ih => exact (Written.whole (r.entry_iff.mpr ⟨_,h⟩)).more ih

theorem Rules.layouts (r : Rules g) (spec : DeclaredSet ws decl) : Written g (ref "storage-layouts") (ws ++ ["\n"]) := by
  obtain ⟨_,rfl,name,nonempty,all,_⟩ := spec
  generalize decl.layouts = items at all
  cases all with
  | nil => contradiction
  | cons first next =>
    have start := Written.whole (r.entry_iff.mpr ⟨_,first⟩)
    have words := start.seq ((entries r next).seq Written.nl)
    have head := (Written.lit "layouts").seq ((Written.name name).seq words)
    exact head.grant (fun _ _ h => .ref (r.forms "storage-layouts" Maps.layouts (by simp [shapes])) h)

def Layouts (g : Grammar.Rules) (ws : List String) (decl : LayoutSet) :=
  DeclaredSet ws decl ∧ Written g (ref "storage-layouts") (ws ++ ["\n"])

theorem Rules.layouts_iff (r : Rules g) : LayoutSet.parse ws = .ok d ↔ Layouts g ws d := by
  rw [Physical.Maps.set_iff]; exact ⟨fun x => ⟨x,r.layouts x⟩,And.left⟩

end ViveProofs.CoreSyntax.Ebnf.Maps
