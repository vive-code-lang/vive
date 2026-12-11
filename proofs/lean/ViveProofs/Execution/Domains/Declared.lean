-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.Reports
import ViveProofs.CoreSyntax.Types.Intervals.Declarations

/-! The original signature assigns a mathematical value to each reported word, with exactly the same encoding a future host argument would receive. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

open ViveProofs.HostEntry
open ViveProofs.CoreSyntax.Types.Intervals (Ranged Formals)
open KeyLower (ports Port)

/-- A Boolean bit, an IEEE payload, or the ABI word for an integer in
    the inclusive interval of its declared, representable type. -/
inductive ValueOf : Ty → UInt64 → Prop
  | fp (bits : Vive.IEEE.Raw p) : ValueOf (.fp p) bits.toNat.toUInt64
  | boolean (b : Bool) : ValueOf .boolean (if b then 1 else 0)
  | integer (kind : ty.intDomain? = some d) (fit : Representable d) (value : d.contains n) : ValueOf ty (intWord n)

private theorem ValueOf.ofBit (h : w ≤ 1) : ValueOf .boolean w := by
  have bound := UInt64.le_iff_toNat_le.mp h
  change _ ≤ 1 at bound
  by_cases eq : w.toNat = 0
  · rw [show w = 0 from UInt64.toNat_inj.mp eq]; exact .boolean false
  have eq : w.toNat = 1 := by omega
  rw [show w = 1 from UInt64.toNat_inj.mp eq]; exact .boolean true

private theorem ValueOf.ofInt (kind : ty.intDomain? = some d) (fit : Representable d)
    (ok : Encodable d w) : ValueOf ty w := by
  rw [←ok.1]
  exact .integer kind fit (by simpa [IntDomain.contains] using ok.2)

private theorem meaning (ranged : Ranged ty) (kind : ty.intDomain?.isSome ∨ ty = .boolean ∨ ∃ p, ty = .fp p)
    (valid : Encodes ty w) : ValueOf ty w := by
  rcases kind with kind | rfl | ⟨p,rfl⟩
  · obtain ⟨d,ty_⟩ := Option.isSome_iff_exists.mp kind
    have fit := ranged.domain ty_
    apply ValueOf.ofInt ty_ fit
    cases ty <;> cases ty_ <;> first | exact valid fit | exact valid
  · exact ValueOf.ofBit valid
  · obtain ⟨bits,rfl⟩ := valid
    exact .fp bits

private theorem formal {p : Port × Nat} (hit : p ∈ published d) :
    ∃ s ∈ d.args, s.live = false ∧ p.1.ty = s.ty := by
  obtain ⟨mem,pub⟩ := List.mem_filter.mp hit
  obtain ⟨slot,idx⟩ := p
  have at_ := List.mem_zipIdx_iff_getElem?.mp mem
  rw [ports,List.getElem?_map] at at_
  obtain ⟨s,decl,rfl⟩ := Option.map_eq_some.mp at_
  exact ⟨s,List.mem_of_getElem? decl,by simpa [KeyLower.port] using (Bool.and_eq_true_iff.mp pub).1,rfl⟩

theorem Results.declared (h : Results d out) (types : Formals d) (ps : ports d = ports q)
    (entry : q.hostEntryResults (byteSlices:=true) = .ok outputs) : Results d out ValueOf := by
  apply h.imp
  rintro p mem _ ⟨name,valid⟩
  obtain ⟨s,src,_,ty⟩ := formal mem
  have ranged := ty.symm ▸ types _ src
  have same : published d = published q := by rw [published,published,ps]
  obtain ⟨t,slot,vacant,kind⟩ := formal (same ▸ mem)
  exact ⟨name,meaning ranged (kind.symm ▸ scalar_result entry slot vacant) valid⟩

private theorem bindInteger {t : Ty} (kind : t.intDomain? = some d) (fit : Representable d) (valid : d.contains n) :
    ∃ x v, Binding rs t x start v #[] ∧ ObjectCodec.Scalar t v (intWord n) := by
  have domain := range_of_contains fit valid
  have word : Encodable d (intWord n) := by
    simp only [Encodable,IntRep.decode_intWord _ _ domain,true_and]
    simpa [IntDomain.contains] using valid
  refine ⟨.word (intWord n),_,?_,.int kind domain.1 domain.2 valid⟩
  cases t <;> cases kind
  case integer => exact .integer word
  case word => exact .word
  case octet => exact .octet word

/-- At its own type the published word can be supplied to the host
    binder again, recovering the scalar and requiring zero bytes. -/
theorem ValueOf.bindable (h : ValueOf t w) : ∃ x v, Binding rs t x start v #[] ∧ ObjectCodec.Scalar t v w := by
  cases h with
  | fp bits => exact ⟨_,_,.fp,.fp bits⟩
  | boolean b =>
    refine ⟨.boolean b,_,.boolean,?_⟩
    cases b <;> exact .boolean (by decide)
  | integer kind fit valid => exact bindInteger kind fit valid

theorem ValueOf.reusable (h : ValueOf ty raw) (p : Checked) (before : Array ByteArray) :
    ∃ input value, bindHostInput p ty input before = .ok (value,before) ∧ ObjectCodec.Scalar ty value raw := by
  obtain ⟨x,v,read,form⟩ := h.bindable (rs:=p.records) (start:=before.size)
  exact ⟨x,v,(ViveProofs.HostEntry.bind_iff (p:=p)).mpr ⟨_,read,by simp⟩,form⟩

end ViveProofs.Execution.Domains
