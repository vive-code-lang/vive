-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Members

namespace Vive.Core.Native.ObjectC
open Vive.C.Objects Reference Reference.ObjectCodec

/-- The C machine's ordered loads and the Reference fold use the same low bytes. -/
theorem load_gather (data : ByteArray) (base width : Nat) :
    C.Objects.load data base width = gather data base width := by
  induction width <;> simp_all [C.Objects.load,gather,word,place,List.range_succ]

theorem every_part (ok : every test shape) (h : (child,k) ∈ parts shape) : every test child := by
  cases shape with
  | scalar => cases h
  | array n elem =>
    obtain ⟨_,_,pair⟩ := List.mem_map.mp h
    cases (Prod.mk.inj pair).1
    rwa [every] at ok
  | product a fs =>
    rw [every, List.all_eq_true] at ok
    exact ok ⟨_,(List.of_mem_zip h).1⟩ (by simp)

theorem interpreted (rep : IntRep) (raw : UInt64) : (C.Scalar.CType.fixed rep).convert raw.toNat = rep.decode raw := by
  obtain ⟨s,w⟩ := rep
  cases s <;> cases w <;>
    simp [C.Scalar.CType.convert,C.Scalar.CType.signed,C.Scalar.CType.bits,IntRep.decode,IntRep.lower,IntRep.bits,IR.WordWidth.bits] <;>
    split <;> omega

/-- Omitting a bound that agrees with the C representation is safe
    even when the original bytes are completely arbitrary. -/
theorem restricted (d : IntDomain) (raw : UInt64) :
    (restrictions d).all (Test.accepts raw) = d.contains (d.rep.decode raw) := by
  have ⟨lo,hi⟩ := decoded d.rep raw
  by_cases a : d.lo = d.rep.lower <;> by_cases b : d.hi = d.rep.upper <;>
    simp [a,b,restrictions,Test.accepts,interpreted,IntDomain.contains,lo,hi]

private theorem integer_some {t : Ty} {d : IntDomain} (kind : t.intDomain? = some d) :
    (decode t raw).isSome = d.contains (d.rep.decode raw) := by
  cases t <;> try contradiction
  all_goals by_cases h : d.contains (d.rep.decode raw) <;> simp [decode,kind,guard,h]

private theorem full (r : IntRep) : (IntDomain.full r).contains (r.decode raw) := by
  have ⟨lo,hi⟩ := decoded r raw
  simp [IntDomain.contains,IntDomain.full,lo,hi]

theorem test_scalar {t : Ty} (ok : t.isScalar) :
    (tests t).all (Test.accepts raw) = (decode t raw).isSome := by
  cases t <;> try contradiction
  case fp => rfl
  case boolean => by_cases h : raw ≤ 1 <;> simp [tests,Test.accepts,decode,guard,h]
  case integer d => rw [integer_some (d := d.storage) rfl,tests,restricted]
  case word => rw [integer_some (d := .word) rfl]; exact (full _).symm
  case octet => rw [integer_some (d := .octet) rfl]; exact (full _).symm

private theorem all_some (xs : List α) (f : α → Option β) :
    (xs.mapM f).isSome = xs.all (fun x => (f x).isSome) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,List.all_cons,←ih]
    cases f x <;> cases xs.mapM f <;> rfl

/-- A scan that inspects only the restricted fields decides whether
    the entire object decodes, including every sibling of a projection. -/
theorem valid (shape : concrete s) (src : ByteArray) (base : Nat) :
    (block s).valid src base = (readObject s src base).isSome := by
  change (schedule s base).all _ = _
  by_cases agg : composite s
  · rw [combine agg, List.all_flatMap, decode_parts agg, Option.isSome_map', decodeParts, all_some]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    have each : ∀ p ∈ parts s, (schedule p.1 (base+p.2)).all (Access.valid src) =
        (readObject p.1 src (base+p.2)).isSome := fun p hit => valid (every_part shape hit) src (base+p.2)
    constructor
    · intro h p hit
      rw [←each p hit,List.all_eq_true]
      exact h p hit
    · intro h p hit
      rw [←List.all_eq_true, each p hit]
      exact h p hit
  · cases s with
    | scalar t =>
      rw [single, List.all_cons,List.all_nil,Bool.and_true,read_scalar]
      simp only [concrete,every] at shape
      simp only [Access.valid,load_gather]
      exact test_scalar shape
    | array | product => contradiction
termination_by sizeOf s
decreasing_by exact smaller hit

end Vive.Core.Native.ObjectC
