-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Model
import ViveProofs.Libraries.BTree.Pages.Mass

namespace ViveProofs.Libraries.BTree.Insert

open Vive.Core Reference Library IndexedSort Pages
open Resident.Stable (Indices)
variable {w u : Indices} {s t : Part} {c : Window}

def wrap (a : Nat) (c : Window) (t : Part) := (c.wrap (.one t)).part a

theorem reorder (outside : List Nat) (a : Nat) (c : Window) (t : Part) :
    (outside++(wrap a c t).pages).Perm ((outside++a::c.rest)++t.pages) := by
  simp only [wrap,Row.part,Window.pages,Row.pages,Window.rest,List.append_assoc,List.cons_append]
  exact List.Perm.append_left outside (.cons a (List.Perm.append_left c.left.pages List.perm_append_comm))

/-- Attach a rewritten child at its existing address.
    Its new page set excludes the parent and siblings. -/
theorem enclose (parent : Block w a h (c.wrap (.one s)))
    (add : Expansion w u (outside++a::c.rest) s.pages t.pages free) (same : t.addr=s.addr)
    (ready : Ready u h t) :
    Block u a h (c.wrap (.one t)) ∧ Expansion w u outside (wrap a c s).pages (wrap a c t).pages free := by
  have pool := add.pool.reorder (reorder outside a c t).symm
  obtain ⟨off,_,safe⟩ := c.clear (List.pairwise_append.mp pool.distinct).2.1
  have e := add.edit
  have limit : c.left.count+0+c.right.count ≤ 9 := by simpa [Row.count] using parent.hdr.bound
  have size : (c.wrap (.one s)).count = (c.wrap (.one t)).count := by simp [Row.count]
  have keep := e.kept _ parent.hdr.toExtent off
  have hdr : Header u a h (c.wrap (.one t)).count := size ▸ parent.hdr.moved e off
  have deep := (c.read.mp parent.read).2.1
  have edge : Read u (a+c.left.count) h (.one t) := by
    apply Read.one
    intro on
    rw [same,keep _ (by omega) (by omega)]
    exact deep.child 0 (by omega) on
  have read := c.replace parent.read edge (.fixed keep limit)
  refine ⟨⟨hdr,read,c.rejoin parent.kids e safe (.one ready)⟩,?_,?_,pool⟩
  · intro n mem
    simp only [wrap,Row.part,Window.pages,Row.pages,List.mem_cons,List.mem_append] at mem ⊢
    rcases mem with eq|((left|mid)|right)
    · exact .inl eq
    · exact .inr (.inl (.inl left))
    · exact .inr (.inl (.inr (add.retain _ mid)))
    exact .inr (.inr right)
  exact e.enlarge fun _ hit => by simp [wrap,Row.part,Row.pages,hit]

theorem ascend {v : Arena} {x : Entry.Needle v} (b : Block w a h (c.wrap (.one s)))
    (sub : post x root w (outside++a::c.rest) s h (lo+c.left.prev.length) m ok ys after) :
    post x root w outside (wrap a c s) (h+1) lo m ok ys after := by
  obtain ⟨u,free,pos,t,rfl,rfl,rfl,child,hit⟩ := sub
  have ready : Ready u h t :=
    ⟨child.live,fun on => Nat.le_trans (((c.family.mp b.kids).2.1 0 (by omega)).2 on) child.count⟩
  obtain ⟨parent,expansion⟩ := enclose b child.growth child.addr ready
  have count : w.map a ≤ u.map a := by rw [b.hdr.count,parent.hdr.count];simp [Row.count]
  have same : (wrap a c t).slots=(wrap a c s).slots := by simp [wrap,Row.part,Row.slots,child.slots]
  refine ⟨u,free,pos,wrap a c t,rfl,rfl,rfl,⟨parent.live,rfl,count,same,expansion⟩,?_⟩
  cases hit with
  | hit key => exact .hit key
  | put miss rank hole => exact .put miss (by rwa [←Nat.add_assoc]) (.down parent hole)

end ViveProofs.Libraries.BTree.Insert
