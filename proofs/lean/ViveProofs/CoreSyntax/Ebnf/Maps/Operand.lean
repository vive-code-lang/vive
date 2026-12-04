-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Maps.Shapes
import ViveProofs.CoreSyntax.Physical.Maps.Resolve

/-! The physical spelling of a layout entry or operand consists
    of its EBNF terminals concatenated into a single word. -/
namespace ViveProofs.CoreSyntax.Ebnf.Maps
open Physical.Maps (Operand Element joined)
open Vive.Core (ByteLayout)

private theorem ident : Packed g id_ s ↔ Header.Name s := by
  constructor
  · rintro ⟨_,h,rfl⟩
    obtain ⟨x,rfl,ok⟩ := name_iff.mp h
    simpa using ok
  · exact Packed.name

private theorem width (k : Rules g) : Packed g layout s ↔ ∃ w : ByteLayout, s = w.spelling := by
  constructor
  · rintro ⟨_,h,rfl⟩
    obtain ⟨x,w,rfl,ok⟩ := k.bytes.layout_iff.mp h
    exact ⟨w,(pack_one _).trans (Physical.Bytes.layout_iff.mp ok)⟩
  · rintro ⟨w,rfl⟩
    exact ⟨[w.spelling],k.bytes.layout_iff.mpr ⟨_,w,rfl,Physical.Bytes.layout_iff.mpr rfl⟩,(pack_one _).symm⟩

theorem Rules.entry_iff (k : Rules g) : Packed g item s ↔ ∃ tag, Element s tag := by
  have body := k.forms "layout-entry" element (by simp [shapes])
  rw [Packed.ref_iff body]
  simp only [element,Packed.seq_iff,ident,Packed.lit_iff,width k]
  constructor
  · rintro ⟨tag,_,rfl,name,_,_,rfl,rfl,layout,rfl⟩
    exact ⟨(tag,layout),by simp [joined,String.append_assoc],name⟩
  · rintro ⟨⟨tag,layout⟩,rfl,key⟩
    exact ⟨tag,":" ++ layout.spelling,String.append_assoc ..,key,":",layout.spelling,rfl,rfl,layout,rfl⟩

theorem Rules.operand_iff (k : Rules g) : Packed g use_ s ↔ Operand s := by
  have body := k.forms "layout-use" operand (by simp [shapes])
  rw [Packed.ref_iff body]
  simp only [operand,Packed.alt_iff,Packed.seq_iff,ident,Packed.lit_iff,width k]
  constructor
  · rintro (⟨l,rfl⟩ | bare | ⟨p,_,rfl,a,_,name,rfl,rfl,b⟩)
    · exact .raw (Physical.Maps.spelling l)
    · exact .raw bare
    · rw [← String.append_assoc]; exact .qualified a b
  · intro h; cases h with
    | raw h => exact .inr (.inl h)
    | @qualified p name a b =>
      exact .inr (.inr ⟨p,":" ++ name,String.append_assoc ..,a,":",name,rfl,rfl,b⟩)

end ViveProofs.CoreSyntax.Ebnf.Maps
