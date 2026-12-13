-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.Atom

/-! An aggregate retains the declared scalar refinements of each field or stored element through later projection. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

open FrameOccupancy.Composition (layout Layout)

def structured : Layout → Bool
  | .choice .. | .product .. | .arrayPrefix .. | .reference .. | .slice .. | .buffer .. | .indexed .. | .cell .. | .cursor .. => true
  | _ => false

def relevant (rs : List Record) (ty : Ty) := refined ty || structured (layout rs ty)

mutual

inductive Valid (rs : List Record) : Ty → Value → Prop where
  | mk (value : Denotes t v) (children : Contents rs (layout rs t) v) : Valid rs t v

inductive Contents (rs : List Record) : Layout → Value → Prop where
  | plain (no : structured k = false) : Contents rs k v
  | reference (item : Valid rs t v) : Contents rs (.reference t) (.reference v)
  | product (length : ts.length = vs.length) (fields : ∀ t v, (t,v) ∈ ts.zip vs → Valid rs t v) :
      Contents rs (.product ts) (.record vs)
  | arrayPrefix (room : vs.length ≤ n) (items : ∀ v ∈ vs, Valid rs t v) :
      Contents rs (.arrayPrefix n t) (.record vs)
  | choice (active : tags[tag.toNat]? = some ts) (fields : Contents rs (.product ts) (.record vs)) :
      Contents rs (.choice tags) (.record (.word tag :: vs))
  | slice (items : ∀ v ∈ xs, Valid rs t v) (bounds : hi ≤ xs.size) : Contents rs (.slice t) (.slice xs lo hi)
  | buffer (items : ∀ v ∈ xs, Valid rs t v) : Contents rs (.buffer t) (.buffer cap xs)
  | indexed (items : ∀ v, some v ∈ xs → Valid rs t v) : Contents rs (.indexed t) (.indexed n xs)
  | cell (item : Valid rs t v) : Contents rs (.cell t) (.buffer 1 #[v])
  | cursor (items : ∀ v ∈ c.contents, Valid rs t v) : Contents rs (.cursor t) (.compact cap c)

end

theorem Valid.value (ok : Valid rs t v) : Denotes t v := by cases ok; assumption

theorem Valid.children (ok : Valid rs t v) : Contents rs (layout rs t) v := by cases ok; assumption

theorem Valid.plain (h : relevant rs t = false) : Valid rs t v := by
  simp only [relevant,Bool.or_eq_false_iff] at h
  exact .mk (Denotes.plain (by simp [h.1])) (.plain h.2)

theorem Valid.integer (valid : Denotes (.integer d) v) : Valid rs (.integer d) v := by
  apply Valid.mk valid (.plain ?_)
  cases e : d.storage == IntDomain.octet <;> simp [layout,Layout.integer,e,structured]

theorem Valid.boolean (valid : Denotes .boolean v) : Valid rs .boolean v := .mk valid (.plain rfl)

theorem Valid.ofContents (children : Contents rs (layout rs t) v) (nested : structured (layout rs t)) : Valid rs t v := by
  refine .mk ?_ children
  cases t <;> first | trivial | contradiction | skip
  rename_i d
  cases e : d.storage == IntDomain.octet <;> simp [layout,Layout.integer,e,structured] at nested

theorem Valid.from (ty : layout rs t = k) (nested : structured k) (data : Contents rs k v) : Valid rs t v :=
  .ofContents (ty.symm ▸ data) (ty.symm ▸ nested)

theorem Valid.ref (h : Valid rs t v) : Valid rs (.ref t) (.reference v) := .mk True.intro (.reference h)

theorem Valid.referenced (h : Valid rs (.ref t) (.reference v)) : Valid rs t v := by
  have contents := h.children
  change Contents rs (.reference t) (.reference v) at contents
  cases contents <;> first | contradiction | assumption

theorem Valid.atType (h : Valid rs t v) (ty : layout rs t = k) : Contents rs k v := ty ▸ h.children

theorem Contents.field (h : Contents rs (.product ts) (.record vs)) (ty : ts[(i : Nat)]? = some t) (pos : vs[i]? = some v) :
    Valid rs t v := by
  cases h with
  | plain => contradiction
  | product _ fields =>
    obtain ⟨a,rfl⟩ := List.getElem?_eq_some_iff.mp ty
    obtain ⟨b,rfl⟩ := List.getElem?_eq_some_iff.mp pos
    have item := List.getElem_mem (l:=ts.zip vs) (show i < (ts.zip vs).length by rw [List.length_zip]; omega)
    rw [List.getElem_zip] at item
    exact fields _ _ item

theorem Contents.arrayItems (h : Contents rs (.product (List.replicate n t)) (.record vs))
    (size : vs.length = n) : ∀ v ∈ vs, Valid rs t v := by
  intro v mem
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  have inside := (List.getElem?_eq_some_iff.mp hit).1
  exact h.field (by rw [getElem?_pos _ _ (by simp; omega),List.getElem_replicate]) hit

theorem Valid.array (items : ∀ v ∈ vs, Valid rs t v) (size : vs.length = n) : Valid rs (.array n t) (.record vs) := by
  refine .mk True.intro ?_
  refine .product (by simp [size]) ?_
  intro ty val hit
  obtain ⟨i,lim,eq⟩ := List.mem_iff_getElem.mp hit
  rw [List.getElem_zip,List.getElem_replicate] at eq
  cases eq
  exact items _ (List.getElem_mem _)

end ViveProofs.Execution.Domains
