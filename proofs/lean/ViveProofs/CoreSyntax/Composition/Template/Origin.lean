-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Template.Retained

/-! Index the physical declaration in the source map of the
    final expansion. The nested word derivation comes with
    the compiler's lexical column map for each emitted row. -/
namespace ViveProofs.CoreSyntax.Composition.Template
open Parser.Family.Fragment (Tree leaves packed)
open Parser.Family.Output (Located)

def ordinal (trees : List Tree) (root : Nat) := (leaves (trees.take root)).length

theorem Retained.at_ {i : Nat} (kept : Retained sg cg trees root name p b rs) (hit : rs[i]? = some r) :
    (leaves trees)[ordinal trees root+i]? = some r := by
  have live := (List.getElem?_eq_some_iff.mp hit).1
  rw [kept.written,List.getElem?_append_right (by unfold ordinal; omega)]
  unfold ordinal
  rwa [Nat.add_sub_cancel_left,List.getElem?_append_left live]

theorem Retained.origin {k : Nat} (doc : Parser.Family.Pass.Document path text deps prep src es last)
    (event : es[k]? = some e) (select : e.cause = .selection b) (part : (parts b)[i]? = some p)
    (member_ : b.family.rows[j]? = some v) (kept : Retained sg cg trees root name p b (interval e b j i p))
    (row : u < p.source.length) :
    ∃ r, (leaves trees)[ordinal trees root+u]? = some r ∧
      (packed (leaves trees)).site? (ordinal trees root+u+1) = some r.origin ∧
      Located text b.body.rows[offset (parts b) i+u]! {number:=b.body.first+offset (parts b) i+u+1} r := by
  obtain ⟨block,out⟩ := doc.copied (List.mem_of_getElem? event) select
  have span := member_span b part
  obtain ⟨r,get,made,_⟩ := picked_at out member_ span row
  have lookup := kept.at_ get
  have live : offset (parts b) i+u < b.body.rows.size := by omega
  exact ⟨r,lookup,Parser.Family.Fragment.site_iff.mpr ⟨r,lookup,rfl⟩,by
    simpa [getElem!_pos b.body.rows (offset (parts b) i+u) live,Nat.add_assoc] using made.located block doc.input live⟩

end ViveProofs.CoreSyntax.Composition.Template
