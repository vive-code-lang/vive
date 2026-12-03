-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Signatures.Selection

namespace ViveProofs.Signatures
open Lean Vive.Surface Vive.Surface.Package Vive.Surface.Driver

/-- All logical candidate names in the input, including private declarations. -/
def candidates (m : Interface) : List String :=
  (m.members.toList.map fun p => qualified m p.1) ++ (m.schemes.toList.map fun p => qualified m p.1)

def names (pkg : String) (ms : List Interface) :=
  ms.flatMap fun m => if m.package = pkg then candidates m else []

private theorem subnames {xs : List α} {rows : List SignatureInfo} (h : Gathers f xs rows) (key : α → String)
    (named : ∀ (x : α), x ∈ xs → ∀ r, f x = .ok (some r) → r.name = key x) :
    (rows.map SignatureInfo.name).Sublist (xs.map key) := by
  induction h with
  | nil => exact .slnil
  | @cons a row xs rs ok _ ih =>
    have tail := ih (fun x hx => named x (List.mem_cons_of_mem _ hx))
    cases row with
    | none => exact tail.cons (key a)
    | some value =>
      have head := named a List.mem_cons_self value ok
      simpa [head] using tail.cons₂ (key a)

private theorem scheme_name {k : String} (h : Coherent m)
    (hit : m.schemes[k]? = some payload) (read : numeric m (k,payload) = .ok (some r)) :
    r.name = qualified m k := by
  obtain ⟨_,_,d,eq,defn⟩ := h.schemes _ _ hit
  have only := (single defn.header).2.1
  obtain ⟨v,ok⟩ := h.numeric hit
  simp only [numeric, ok] at read
  cases read
  obtain ⟨_,_,decl,_,rfl⟩ := scheme_iff.mp ok
  rw [only] at decl
  cases decl
  change qualified m d.name.text = _
  rw [eq]

theorem Inventory.names (h : Inventory m e rs) (ready : Coherent m) :
    (rs.map SignatureInfo.name).Sublist (candidates m) := by
  obtain ⟨_,_,_,a,b,rfl⟩ := h
  unfold candidates
  rw [List.map_append]
  apply List.Sublist.append
  · apply subnames a
    rintro ⟨k,f⟩ mem r pass
    obtain ⟨_,rfl⟩ := member_iff.mp pass
    change qualified m f.name.text = _
    rw [ready.named _ _ (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem)]
  · apply subnames b
    rintro ⟨k,v⟩ mem r pass
    exact scheme_name ready (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem) pass

theorem Catalog.names (h : Catalog pkg entry ms rows) (ready : ∀ m ∈ ms, Coherent m) :
    (rows.map SignatureInfo.name).Sublist (names pkg ms) := by
  induction h with
  | nil => exact .slnil
  | skip other _ ih =>
    have tail := ih (fun m hm => ready m (List.mem_cons_of_mem _ hm))
    simpa [Signatures.names, other] using tail
  | keep root inv _ ih =>
    have tail := ih (fun m hm => ready m (List.mem_cons_of_mem _ hm))
    have first := inv.names (ready _ List.mem_cons_self)
    simpa [Signatures.names,root] using first.append tail

abbrev Unique (rows : List SignatureInfo) := (rows.map SignatureInfo.name).Nodup

theorem Catalog.unique (h : Catalog pkg e ms rows) (snap : Snapshot logical ms)
    {ordered : List SignatureInfo} (valid : (Signatures.names pkg ms).Nodup) (perm : ordered.Perm (selected e rows)) : Unique ordered := by
  have original := (h.names snap.coherent).nodup valid
  have sub : (selected e rows).Sublist rows := List.filter_sublist
  exact (perm.symm.map SignatureInfo.name).nodup ((sub.map SignatureInfo.name).nodup original)

end ViveProofs.Signatures
