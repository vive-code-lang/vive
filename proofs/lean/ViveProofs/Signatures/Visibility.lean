-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Signatures.Coherence
import ViveProofs.Signatures.Inventory

namespace ViveProofs.Signatures
open Lean Vive.Surface Vive.Surface.Package Vive.Surface.Driver

/-- An explicit request names a private logical member, including a
    registered finalizer whose serialized public flag was set. -/
def Hidden (m : Interface) (entry : Option String) : Prop :=
  ∃ key f, m.members[key]? = some f ∧ ¬ Public m key f ∧ entry = some (qualified m key)

def PhysicalOnly (m : Interface) (entry : Option String) : Prop :=
  ∃ key symbol, m.core[key]? = some symbol ∧ Physical m key ∧ entry = some (qualified m key)

theorem logical_iff : LogicalSelection m entry ↔ ¬ PhysicalOnly m entry := by
  constructor
  · rintro all ⟨k,s,hit,physical,eq⟩
    exact all k s hit eq physical
  · intro h k s hit eq physical
    exact h ⟨k,s,hit,physical,eq⟩

theorem Coherent.numeric {k : String} (h : Coherent m) (found : m.schemes[k]? = some s) :
    ∃ row, schemeInfo m s = .ok row := by
  obtain ⟨_,_,_,_,src⟩ := h.schemes k s found
  obtain ⟨_,only,_,f,_,fn,_⟩ := single src.header
  exact ⟨_,scheme_iff.mpr ⟨_,f,by rw [only],fn,rfl⟩⟩

theorem inventory_available (known : Coherent m) :
    (∃ rows, Inventory m entry rows) ↔ ¬ PhysicalOnly m entry ∧ ¬ Hidden m entry := by
  constructor
  · rintro ⟨_,logical,_,_,members,_⟩
    refine ⟨logical_iff.mp logical,?_⟩
    rintro ⟨k,f,hit,private_,rfl⟩
    obtain ⟨_,read⟩ := members.ready (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hit)
    obtain ⟨_,err⟩ := hidden private_
    unfold member at read
    rw [err] at read
    contradiction
  · rintro ⟨logical,h⟩
    have members (x) (hx : x ∈ m.members.toList) : ∃ r, member m entry x = .ok r := by
      obtain ⟨k,f⟩ := x
      by_cases pub : Public m k f
      · exact ⟨_,member_iff.mpr ⟨pub,rfl⟩⟩
      refine ⟨_,skipped_iff.mpr ⟨pub, ?_⟩⟩
      exact fun eq => h ⟨k,f,Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hx,pub,eq⟩
    have schemes (x) (hx : x ∈ m.schemes.toList) : ∃ r, numeric m x = .ok r := by
      obtain ⟨k,s⟩ := x
      obtain ⟨v,ok⟩ := known.numeric (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hx)
      exact ⟨some v, by unfold numeric; rw [ok]; rfl⟩
    obtain ⟨a,ordinary⟩ := Gathers.of_ready _ _ members
    obtain ⟨b,numeric⟩ := Gathers.of_ready _ _ schemes
    exact ⟨_,logical_iff.mpr logical,a,b,ordinary,numeric,rfl⟩

/-- Each row in the report names a member of its own interface, whether
    ordinary or numeric. Its name is excluded from the private finalizers. -/
theorem Published.named (decl : Published m row) (coh : Coherent m) :
    ∃ name, row.name = qualified m name ∧ name ∉ m.privateFinalizers ∧
      ((∃ f, m.members[name]? = some f ∧ f.public ∧ row = ordinary m f) ∨
       (∃ p d s, m.schemes[name]? = some s ∧ Definition m.path m.name m.origin p d s ∧ scheme m s row)) := by
  cases decl with
  | @member name f hit pub eq =>
    cases eq
    refine ⟨name,?_,pub.2,.inl ⟨f,hit,pub.1,rfl⟩⟩
    change qualified m f.name.text = _
    rw [coh.named _ _ hit]
  | @numeric s name hit desc =>
    obtain ⟨disjoint,p,d,origin,checked⟩ := coh.schemes _ _ hit
    refine ⟨name,?_,fun final => disjoint (coh.finalizers _ final),.inr ⟨p,d,s,hit,checked,desc⟩⟩
    obtain ⟨q,f,only,_,rfl⟩ := desc
    rw [(single checked.header).2.1] at only
    cases only
    change qualified m d.name.text = _
    rw [origin]

end ViveProofs.Signatures
