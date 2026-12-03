-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Image
import Vive.Core.Reference.ObjectCodec.Schema

namespace Vive.Core.Reference.ObjectCodec
open FrameOccupancy.Composition (Shaped layout Layout)

theorem paired {xs : List α} {ys : List β} : (a,b) ∈ xs.zip ys ↔ ∃ i : Nat, xs[i]? = some a ∧ ys[i]? = some b := by
  constructor
  · intro hit
    obtain ⟨i, bound, get⟩ := List.getElem_of_mem hit
    rw [List.getElem_zip, Prod.mk.injEq] at get
    exact ⟨i, List.getElem?_eq_some_iff.mpr ⟨_,get.1⟩, List.getElem?_eq_some_iff.mpr ⟨_,get.2⟩⟩
  · rintro ⟨i, x, y⟩
    obtain ⟨ha, rfl⟩ := List.getElem?_eq_some_iff.mp x
    obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.mp y
    have from_ := List.getElem_mem (l := xs.zip ys) (show i < (xs.zip ys).length by rw [List.length_zip]; omega)
    simpa only [List.getElem_zip] using from_

private theorem between {fs : List ObjectShape} {ts : List Ty} {ks : List Nat} {vs : List Value}
    (length : fs.length = ts.length) (h : ((c,k),v) ∈ (fs.zip ks).zip vs) :
    ∃ f : {x // x ∈ fs}, ∃ t, f.val = c ∧ (f,t) ∈ fs.attach.zip ts ∧ (t,v) ∈ ts.zip vs := by
  obtain ⟨i, hit, val⟩ := paired.mp h
  obtain ⟨index, entry⟩ := List.getElem?_eq_some_iff.mp hit
  have a : i < fs.attach.length := by simp only [List.length_zip] at index; simp; omega
  have b : i < ts.length := by rw [←length]; simpa using a
  refine ⟨fs.attach[i], ts[i], ?_, paired.mpr ⟨i, getElem?_pos fs.attach i a, getElem?_pos ts i b⟩,
    paired.mpr ⟨i, getElem?_pos ts i b, val⟩⟩
  rw [List.getElem_zip, Prod.mk.injEq] at entry
  simpa using entry.1

private theorem replicated (has : v ∈ (xs : List Value)) (size : xs.length = n) : (t, v) ∈ (List.replicate n t).zip xs := by
  obtain ⟨i, bound, entry⟩ := List.getElem_of_mem has
  exact paired.mpr ⟨i, by simp [←size, bound], List.getElem?_eq_some_iff.mpr ⟨bound, entry⟩⟩

private theorem values [Resources] {kind : Kind} {test : Ty → Bool} {shape : ObjectShape}
    (logical : ∀ t v, test t → Shaped rs (layout rs t) v → ∃ bits, kind t v bits)
    (covered : every test shape) (spec : ObjectShape.describes rs shape ty)
    (stored : Shaped rs (layout rs ty) val) (off : Nat) : Image kind (fun _ _ => True) shape off val := by
  rw [ObjectShape.describes.eq_def] at spec
  split at spec <;> try contradiction
  · obtain ⟨eq, _⟩ := Bool.and_eq_true_iff.mp spec
    cases eq_of_beq eq
    rw [every] at covered
    obtain ⟨_, item⟩ := logical _ _ covered stored
    exact .scalar item (fun _ _ => True.intro)
  · obtain ⟨eq, desc⟩ := Bool.and_eq_true_iff.mp spec
    cases eq_of_beq eq
    rw [every] at covered
    rw [layout] at stored
    cases stored with
    | product len fields =>
      refine .fields rfl (by simpa [parts] using len.symm) ?_
      intro c k v has
      obtain ⟨field, item⟩ := List.of_mem_zip has
      obtain ⟨_, _, eq⟩ := List.mem_map.mp field
      cases (Prod.mk.inj eq).1
      exact values logical covered desc (fields _ _ (replicated item (by simpa using len.symm))) _
  · rename_i a fs name args
    cases found : rs.find? (·.name == name) <;> simp only [found, Option.any_none, Option.any_some] at spec
    · contradiction
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at spec
    obtain ⟨⟨⟨⟨⟨_,owned⟩,plain⟩,_⟩,size⟩,sub⟩ := spec
    simp only [layout, found, owned, Bool.false_eq_true, ↓reduceIte, plain] at stored
    rw [every] at covered
    cases stored with
    | product len fields =>
      refine .fields rfl (by simpa [parts, ObjectShape.product_offsets, size] using len.symm) ?_
      intro c k v has
      obtain ⟨f, t, rfl, spec, cell⟩ := between size has
      exact values logical (List.all_eq_true.mp covered f (by simp))
        (List.all_eq_true.mp sub (f,t) spec) (fields _ _ cell) _
termination_by sizeOf shape
decreasing_by
  · simp_all; omega
  · have := List.sizeOf_lt_of_mem f.property
    simp_all; omega

private theorem carried [Resources] {t : Ty} (type_ : t.isScalar) (typed : Shaped rs (layout rs t) v) : ∃ b, Carrier v b := by
  cases t <;> try contradiction
  case integer d =>
    simp only [layout, Layout.integer] at typed
    split at typed <;> cases typed <;> exact ⟨_, by constructor⟩
  all_goals cases typed; exact ⟨_, by constructor⟩

/-- At a typed write, every scalar has a carrier and every tuple
    has the arity required by the layout embedded in the operation. -/
theorem writable [Resources] (valid : concrete shape) (spec : ObjectShape.describes rs shape ty)
    (stored : Shaped rs (layout rs ty) val) : Writable shape val :=
  values (fun _ _ typ v => carried typ v) valid spec stored _

private theorem low_wide (x : UInt64) : low x 8 = x := by
  apply UInt64.toNat_inj.mp
  rw [low_nat]
  exact Nat.mod_eq_of_lt (UInt64.toNat_lt _)

private theorem wide {t : Ty} (spec : t.intDomain? = some d) (width : d.rep.width = .u64)
    (all : d.unrestricted) (x : UInt64) : Scalar t (.word x) x := by
  have bits : d.rep.bits = 64 := by rw [IntRep.bits, width]; rfl
  have same := pattern d.rep x
  rw [bits] at same
  change low _ 8 = low _ 8 at same
  rw [low_wide, low_wide] at same
  have range := decoded d.rep x
  have eq : d = IntDomain.full d.rep := eq_of_beq all
  have lo : d.lo = d.rep.lower := congrArg IntDomain.lo eq
  have hi : d.hi = d.rep.upper := congrArg IntDomain.hi eq
  have contains : d.contains (d.rep.decode x) := by simp [IntDomain.contains, lo, hi, range.1, range.2]
  have no : d ≠ .octet := by rintro rfl; cases width
  simpa [integerValue, no, same] using Scalar.int spec range.1 range.2 contains

private theorem unsigned {t : Ty} (spec : t.intDomain? = some .octet) (x : UInt8) :
    Scalar t (.octet x) x.toUInt64 := by
  have bound := UInt8.toNat_lt x
  have eq : intWord (x.toNat : Int) = x.toUInt64 := by
    have bits := intWord_nat (x.toNat : Int)
    apply UInt64.toNat_inj.mp
    rw [UInt8.toNat_toUInt64]
    omega
  have lo : IntDomain.octet.rep.lower ≤ (x.toNat : Int) := by change 0 ≤ (x.toNat : Int); omega
  have hi : (x.toNat : Int) ≤ IntDomain.octet.rep.upper := by change (x.toNat : Int) ≤ 255; omega
  have range : IntDomain.octet.contains x.toNat := by
    simp only [IntDomain.contains, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨lo,hi⟩
  simpa [integerValue, eq] using Scalar.int spec lo hi range

private theorem total [Resources] {t : Ty} (universal : full t) (typed : Shaped rs (layout rs t) v) : ∃ b, Scalar t v b := by
  cases t <;> try contradiction
  case word => cases typed; exact ⟨_, wide rfl rfl rfl _⟩
  case octet => cases typed; exact ⟨_, unsigned rfl _⟩
  case fp => cases typed; exact ⟨_, .fp _⟩
  case integer d =>
    by_cases byte : d = .octet
    · subst d
      cases typed
      exact ⟨_, unsigned rfl _⟩
    · simp [full, byte] at universal
      simp [layout, Layout.integer, byte] at typed
      cases typed
      exact ⟨_, wide rfl universal.1 universal.2 _⟩

theorem unrestricted [Resources] (valid : every full shape) (spec : ObjectShape.describes rs shape ty)
    (stored : Shaped rs (layout rs ty) val) : Representable shape val :=
  values (kind := Scalar) (fun _ _ typ v => total typ v) valid spec stored _

end Vive.Core.Reference.ObjectCodec
