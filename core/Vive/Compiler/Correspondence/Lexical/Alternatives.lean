-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Shape

/-! A tagged alternative occupies the same total width as every other
    alternative of its type. Only the active payload is interpreted
    against its fields. Each inactive lane must be zero. -/
namespace Vive.Compiler.Correspondence.Lexical
def Packet.pack (cap : Nat) (tag zero : α) (values : Packet α) : Packet α :=
  tag :: (values ++ List.replicate (cap-values.length) zero)

theorem Packet.map_pack (f : α → β) :
    (pack cap tag zero xs).map f = pack cap (f tag) (f zero) (xs.map f) := by
  simp [pack]

namespace Shape

def capacity : List Shape → Nat
  | [] => 0
  | x::xs => max x.width (capacity xs)

theorem fits_capacity {x : Shape} (h : x ∈ xs) : x.width ≤ capacity xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih h) (Nat.le_max_right ..)

def variant (s : Shape) (tag : UInt64) (cap : Nat) :=
  (atom (.fixed tag)).product (s.product (zeros (cap-s.width)))

private theorem singleton {d : Domain} : (atom d).contains xs ↔ ∃ w, xs = [w] ∧ d.contains w := by
  rcases xs with _ | ⟨x,_ | ⟨y,ys⟩⟩ <;> simp [atom,Row.holds]

theorem variant_iff : (variant s tag cap).contains xs ↔
    ∃ payload, s.contains payload ∧ xs = Packet.pack cap tag 0 payload := by
  constructor
  · intro r
    obtain ⟨_,y,rfl,l,tail⟩ := product_iff.mp r
    obtain ⟨_,rfl,e⟩ := singleton.mp l
    obtain rfl := Domain.fixed_iff.mp e
    obtain ⟨vals,z,rfl,good,r⟩ := product_iff.mp tail
    rw [zeros_iff] at r
    exact ⟨vals,good,by simp [Packet.pack,r,size good]⟩
  · rintro ⟨vals,h,rfl⟩
    apply product_iff.mpr
    refine ⟨[tag],_,rfl,by simp,product_iff.mpr ⟨vals,_,rfl,h,?_⟩⟩
    simp [size h]

theorem variant_width (ok : s.width ≤ cap) : (variant s tag cap).width = 1+cap := by
  simp only [variant,product,zeros,atom,row,List.length_cons,List.length_nil,List.length_replicate]
  omega

def variants (xs : List Shape) : List Shape :=
  xs.zipIdx.filterMap fun (s,i) =>
    if i < 2^64 then some (variant s i.toUInt64 (capacity xs)) else none

private theorem member_variant : t ∈ variants xs ↔
    ∃ (i : Nat) (s : Shape), xs[i]? = some s ∧ i < 2^64 ∧ t = variant s i.toUInt64 (capacity xs) := by
  constructor
  · intro r
    obtain ⟨⟨s,i⟩,k,q⟩ := List.mem_filterMap.mp r
    have seen : xs[i]? = some s := List.mem_zipIdx_iff_getElem?.mp k
    by_cases h : i < 2^64
    · exact ⟨i,s,seen,h,by simpa only [if_pos h,Option.some.injEq] using q.symm⟩
    · simp [h] at q
  · rintro ⟨i,s,h,k,rfl⟩
    exact List.mem_filterMap.mpr ⟨(s,i),List.mem_zipIdx_iff_getElem?.mpr h,by simp [k]⟩

def choice (xs : List Shape) : Shape where
  width := 1+capacity xs
  rows := (variants xs).flatMap (·.rows)
  sized := by
    intro r mem
    obtain ⟨v,h,r'⟩ := List.mem_flatMap.mp mem
    rw [v.sized r r']
    obtain ⟨i,s,hit,_,rfl⟩ := member_variant.mp h
    exact variant_width (fits_capacity (List.mem_of_getElem? hit))

theorem choice_iff : (choice xs).contains words ↔
    ∃ (tag : UInt64) (s : Shape) (payload : Packet), xs[tag.toNat]? = some s ∧
      s.contains payload ∧ words = Packet.pack (capacity xs) tag 0 payload := by
  constructor
  · rintro ⟨r,mem,v⟩
    obtain ⟨z,h,k⟩ := List.mem_flatMap.mp mem
    obtain ⟨i,s,seen,bnd,rfl⟩ := member_variant.mp h
    obtain ⟨payload,w,eq⟩ := variant_iff.mp (show (variant s i.toUInt64 (capacity xs)).contains _ from ⟨r,k,v⟩)
    have fit : i.toUInt64.toNat = i := Nat.mod_eq_of_lt bnd
    exact ⟨i.toUInt64,s,payload,by rwa [fit],w,eq⟩
  · rintro ⟨tag,s,v,seen,ok,eq⟩
    let alt := variant s tag (capacity xs)
    have h : alt ∈ variants xs := member_variant.mpr ⟨tag.toNat,s,seen,tag.toNat_lt,by simp [alt]⟩
    obtain ⟨r,k,v⟩ := variant_iff.mpr ⟨v,ok,eq⟩
    exact ⟨r,List.mem_flatMap.mpr ⟨alt,h,k⟩,v⟩

private def ofType (named : String → Except String Shape) : Surface.Ty → Except String Shape
  | .named n => named n
  | .result l r => do return choice [← ofType named l, ← ofType named r]
  | ty => .error s!"expected a copyable value, found {ty.spelling}"

private def resolve (t : Surface.TypeEnv) : Nat → String → Except String Shape
  | 0,n => (Domain.read t (.named n)).map atom
  | k+1,n => do
    if let some fs := t.records[n]? then
      return fields (← fs.toList.mapM (ofType (resolve t k) ∘ Prod.snd))
    if let some arms := t.sums[n]? then
      let rows ← arms.toList.mapM fun (_,args) => do
        return fields (← args.toList.mapM (ofType (resolve t k)))
      return choice rows
    (Domain.read t (.named n)).map atom

/-- Each step into a named product or sum descends the acyclic
    declaration graph. A Result descends its own type expression. -/
def read (types : Surface.TypeEnv) := ofType (resolve types (types.records.size+types.sums.size))

end Shape

end Vive.Compiler.Correspondence.Lexical
