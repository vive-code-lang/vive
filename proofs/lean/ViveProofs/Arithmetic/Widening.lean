-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Numeric
import Vive.Core.Optimize.Loops.Ordered.Body
import ViveProofs.Arithmetic.Evaluation

namespace ViveProofs.Arithmetic
open Vive.Core Vive.Surface.Frame

private theorem cast_exact (fit : InRange r n) (dst : Representable d)
    (lower : d.lo ≤ n) (upper : n ≤ d.hi) :
    (IntOp.mk .cast r d).eval (intWord n) (intWord n) = some (intWord n) := by
  rw [eval_eq (.mk .cast r d) n n dst fit fit]
  simp [meaning, checked, lower, upper]

/-- Every checked conversion traversed by a bulk transfer is an identity
    on the range supplied by its load, even if the types narrow. -/
theorem load_cast_exact (allowed : Loops.Ordered.preservesLoad layout rep d)
    (dst : Representable d) (input : 0 ≤ n ∧ n ≤ (layout.maxValue.toNat : Int)) :
    (IntOp.mk .cast rep d).eval (intWord n) (intWord n) = some (intWord n) := by
  have low : rep.lower ≤ 0 := by
    obtain ⟨signed, width⟩ := rep
    cases signed <;> cases width <;> decide
  simp [Loops.Ordered.preservesLoad] at allowed
  apply cast_exact (dst := dst)
  · unfold InRange
    omega
  · omega
  · omega

/-- The same bounded loads survive a bit conversion. The source word
    already denotes a nonnegative integer within both representations. -/
theorem load_bits_exact (allowed : Loops.Ordered.preservesLoad layout rep d)
    (dst : Representable d) (input : 0 ≤ n ∧ n ≤ (layout.maxValue.toNat : Int)) :
    (IntOp.mk .bits rep d).eval (intWord n) (intWord n) = some (intWord n) := by
  have exactValue := load_cast_exact allowed dst input
  simp +decide [IntOp.eval, IntFn.checked] at exactValue ⊢
  exact exactValue.2

/-- For a known non-floating operand, the typed cast uses the
    explicit conversion rule of `integerFit`. -/
theorem explicit_fit (shapes : RecordShapes) (source : shapes.scalar? u = some a)
    (target : shapes.scalar? v = some b) (operand : shapes.floatName? u = none) :
    shapes.castInput resolve (some u) (some v) =
      .integer {fit := shapes.integerFit (some u) (some v) true} := by
  simp [RecordShapes.floatName?,source] at operand
  by_cases names : u = v
  · subst v
    simp [RecordShapes.castInput,RecordShapes.integerFit,scalarFit,Id.run,source,operand]
  simp [RecordShapes.castInput,RecordShapes.integerFit,Id.run,names,source,target,operand]

/-- Copying instead of converting preserves the exact declared range. -/
theorem identity_exact (shapes : RecordShapes) (same : shapes.integerFit (some u) (some v) explicit = .identity)
    (source : shapes.scalar? u = some a) (target : shapes.scalar? v = some b)
    (left : a.intDomain? = some x) (right : b.intDomain? = some y) : a = b := by
  by_cases names : u = v
  · subst v
    exact Option.some.inj (source.symm.trans target)
  by_cases types : a = b
  · exact types
  simp [RecordShapes.integerFit,scalarFit,Id.run,names,source,target,types,left,right] at same
  repeat' first | contradiction | split at same

/-- Pairing compares only declared operand types. It runs at most one
    conversion, into the other operand's domain. -/
theorem integer_operands {m : Type → Type} [Monad m] [LawfulMonad m] (shapes : RecordShapes)
    (cast : String → String → IntDomain → m String) :
    let paired := shapes.integerOperands x y left right cast
    paired = pure (x,y) ∨ ∃ a b d, left = some a ∧ right = some b ∧
      ((shapes.widening? a b = some d ∧ paired = (do return (← cast x b d,y))) ∨
       (shapes.widening? b a = some d ∧ paired = (do return (x,← cast y a d)))) := by
  cases left <;> cases right <;> try exact .inl rfl
  rename_i a b
  simp only [RecordShapes.integerOperands]
  cases h : shapes.widening? a b with
  | some d => exact .inr ⟨a,b,d,rfl,rfl,.inl ⟨h,rfl⟩⟩
  | none =>
    cases k : shapes.widening? b a with
    | none => exact .inl (by simp)
    | some d => exact .inr ⟨a,b,d,rfl,rfl,.inr ⟨k,by simp⟩⟩

/-- An implicit promotion between integers preserves signedness and
    never crosses a nominal type boundary. -/
theorem implicit_widening (shapes : RecordShapes)
    (allowed : (shapes.widening? u v).isSome)
    (source : shapes.scalar? u = some a) (target : shapes.scalar? v = some b)
    (left : a.intDomain? = some x) (right : b.intDomain? = some y) :
    x.rep.signed = y.rep.signed ∧ x.rep.bits ≤ y.rep.bits ∧
    y.lo ≤ x.lo ∧ x.hi ≤ y.hi ∧ x ≠ y ∧
    (∀ i, a = .integer i ∨ b = .integer i → i.name? = none) := by
  unfold RecordShapes.widening? RecordShapes.integerFit scalarFit at allowed
  simp only [source,target,left,right,Id.run,pure,bind] at allowed
  repeat' split at allowed <;> try contradiction
  rename_i _ _ anon _ _ _ bounds eligible
  simp at eligible anon
  refine ⟨eligible.1.1,eligible.1.2,bounds.1,bounds.2,eligible.2,?_⟩
  intro i hit
  have unnamed : i.name?.isSome = false := by
    rcases hit with rfl | rfl
    · exact anon.1
    · exact anon.2
  simpa using unnamed

private theorem same_domain (x y : IntDomain) (s : x.rep.signed = y.rep.signed)
    (w : x.rep.bits = y.rep.bits) (lo : x.lo = y.lo) (hi : x.hi = y.hi) : x = y := by
  obtain ⟨⟨a,m⟩,l,r⟩ := x
  obtain ⟨⟨b,n⟩,i,j⟩ := y
  cases m <;> cases n <;> simp_all [IntRep.bits,IR.WordWidth.bits]

/-- If two supplied integer types can each receive every argument,
    they denote the same type. Aliases can give it different spellings. -/
theorem integer_peer_unique (shapes : RecordShapes) (names : List String)
    (us : u ∈ names) (vs : v ∈ names)
    (uAll : ∀ n ∈ names, shapes.integerFit (some n) (some u) ≠ .checked)
    (vAll : ∀ n ∈ names, shapes.integerFit (some n) (some v) ≠ .checked)
    (source : shapes.scalar? u = some a) (target : shapes.scalar? v = some b)
    (left : a.intDomain? = some x) (right : b.intDomain? = some y) : a = b := by
  cases f : shapes.integerFit (some u) (some v) with
  | checked => exact (vAll u us f).elim
  | identity => exact identity_exact shapes f source target left right
  | wider d =>
    cases g : shapes.integerFit (some v) (some u) with
    | checked => exact (uAll v vs g).elim
    | identity => exact (identity_exact shapes g target source right left).symm
    | wider e =>
      obtain ⟨sgn,w,lo,hi,ne,_⟩ := implicit_widening shapes
        (by simp [RecordShapes.widening?,f,IntegerFit.promotion?]) source target left right
      obtain ⟨_,z,h,k,_⟩ := implicit_widening shapes
        (by simp [RecordShapes.widening?,g,IntegerFit.promotion?]) target source right left
      exact (ne (same_domain x y sgn (by omega) (by omega) (by omega))).elim

private theorem widening_contains (shapes : RecordShapes)
    (allowed : (shapes.integerFit (some u) (some v) explicit).promotion? = some y)
    (source : shapes.scalar? u = some a) (target : shapes.scalar? v = some b)
    (left : a.intDomain? = some x) (right : b.intDomain? = some y)
    (input : x.contains n) : y.contains n := by
  have bounds : y.lo ≤ x.lo ∧ x.hi ≤ y.hi := by
    by_cases h : y.lo ≤ x.lo ∧ x.hi ≤ y.hi
    · exact h
    · unfold RecordShapes.integerFit scalarFit at allowed
      simp only [source,target,left,right,if_neg h] at allowed
      by_cases names : u = v <;> by_cases types : a = b <;>
        simp [names, types, Id.run, IntegerFit.promotion?] at allowed
  simp [IntDomain.contains] at input ⊢
  omega

/-- A conversion into a domain containing the input domain preserves its value. -/
theorem widening_exact (shapes : RecordShapes)
    (allowed : (shapes.integerFit (some u) (some v) explicit).promotion? = some y)
    (source : shapes.scalar? u = some a) (target : shapes.scalar? v = some b)
    (left : a.intDomain? = some x) (right : b.intDomain? = some y)
    (src : Representable x) (dst : Representable y) (input : x.contains n) :
    (IntOp.mk .cast x.rep y).eval (intWord n) (intWord n) = some (intWord n) := by
  have contains := widening_contains shapes allowed source target left right input
  have fit := range_of_contains src input
  simp [IntDomain.contains] at contains
  exact cast_exact fit dst contains.1 contains.2

/-- For any source encoding, a widening bit conversion publishes the
    canonical word for its signed or unsigned value. Reading the result
    through the destination representation recovers that value. -/
theorem widening_bits_exact (shapes : RecordShapes)
    (allowed : (shapes.integerFit (some u) (some v) explicit).promotion? = some y)
    (source : shapes.scalar? u = some a) (target : shapes.scalar? v = some b)
    (left : a.intDomain? = some x) (right : b.intDomain? = some y)
    (dst : Representable y) (input : x.contains (x.rep.decode raw)) :
    (IntOp.mk .bits x.rep y).eval raw raw = some (intWord (x.rep.decode raw)) ∧
      y.rep.decode (intWord (x.rep.decode raw)) = x.rep.decode raw := by
  have contains := widening_contains shapes allowed source target left right input
  have identity := decode_exact y.rep _ (range_of_contains dst contains)
  refine ⟨?_, identity⟩
  simp +decide [IntOp.eval, IntFn.checked, identity]

/-- Both encodings of a Boolean survive promotion, including a checked
    cast to a restricted range. -/
theorem boolean_widening_exact (shapes : RecordShapes)
    (allowed : (shapes.integerFit (some u) (some v) explicit).promotion? = some d)
    (source : shapes.scalar? u = some .boolean) (target : shapes.scalar? v = some b)
    (right : b.intDomain? = some d) (dst : Representable d) (value : n = 0 ∨ n = 1) :
    (IntOp.mk .cast IntDomain.word.rep d).eval (intWord n) (intWord n) = some (intWord n) ∧
    (IntOp.mk .bits IntDomain.word.rep d).eval (intWord n) (intWord n) = some (intWord n) := by
  have fits : d.contains n := by
    by_cases inside : d.contains n
    · exact inside
    have left : Ty.boolean.intDomain? = none := rfl
    unfold RecordShapes.integerFit scalarFit at allowed
    simp only [source,target,left,right] at allowed
    rcases value with rfl | rfl <;> by_cases names : u = v <;> by_cases types : Ty.boolean = b <;>
      simp [inside,names,types,Id.run,IntegerFit.promotion?] at allowed
  have raw : InRange IntDomain.word.rep n := by rcases value with rfl | rfl <;> decide
  simp [IntDomain.contains] at fits
  have exactValue := cast_exact raw dst fits.1 fits.2
  refine ⟨exactValue,?_⟩
  simp +decide [IntOp.eval, IntFn.checked] at exactValue ⊢
  exact exactValue.2

/-- A byte set tests the word encoding of the completed subject. -/
theorem encoded_subject (rep : IntRep) (raw : UInt64) :
    (IntOp.mk .bits rep .word).eval raw raw = some (intWord (rep.decode raw)) := by
  simp +decide [IntOp.eval,IntFn.checked]
  rw [← UInt64.toNat_inj,encode_nat,decode_encode,encode_nat]
  change ((rep.decode raw % 2^64) % 2^64).toNat = _
  rw [Int.emod_emod]

/-- Translating the selector and labels by the same modular offset
    preserves equality throughout the integer representation. -/
theorem integer_match (a : InRange rep x) (b : InRange rep y) (bias : UInt64) :
    ((IntOp.mk .bits rep .word).eval (intWord x) (intWord x)).map (· + bias) =
      some (intWord y + bias) ↔ x = y := by
  rw [encoded_subject, decode_exact rep x a]
  simp only [Option.map, Option.some.injEq]
  constructor
  · intro h
    have := congrArg (fun w => rep.decode (w - bias)) h
    simpa only [UInt64.add_sub_cancel, decode_exact rep x a, decode_exact rep y b] using this
  · rintro rfl; rfl

/-- Sign extension keeps every negative integer distinct from every byte. -/
theorem encoded_byte_member (rep : IntRep) (raw : UInt64) (byte : UInt8) :
    (intWord (rep.decode raw)).toNat = byte.toNat ↔ rep.decode raw = (byte.toNat:Int) := by
  have bounds : -2^63 ≤ rep.lower ∧ rep.upper < 2^64 := by
    obtain ⟨s,w⟩ := rep
    cases s <;> cases w <;> decide
  have fit : InRange rep (rep.decode raw) := by rw [decode_eq]; exact represent_range ..
  have := byte.toNat_lt
  rw [encode_nat]
  unfold InRange at fit
  omega

private theorem encoded_value (valid : Representable d) (low : 0 ≤ d.lo) (fits : d.contains v) :
    ((intWord v).toNat : Int) = v := by
  have limit : d.rep.upper < 2^64 := by
    obtain ⟨signed,width⟩ := d.rep
    cases signed <;> cases width <;> decide
  have upper := valid.2.2
  simp [IntDomain.contains] at fits
  have positive : 0 ≤ v := by omega
  have small : v < 2^64 := by omega
  rw [encode_nat,Int.emod_eq_of_lt positive small]
  exact Int.toNat_of_nonneg positive

/-- A nonnegative domain and a literal admitted by that domain have
    exactly the same equality and order in their word encodings. -/
theorem direct_word_test (cmp : IR.Cmp) (valid : Representable d) (low : 0 ≤ d.lo)
    (left : d.contains a) (right : d.contains b) :
    (IntOp.mk (match cmp with | .eq => .eq | .lt => .lt | .le => .le) d.rep d).eval
      (intWord a) (intWord b) = some (if cmp.eval (intWord a) (intWord b) then 1 else 0) := by
  have x := encoded_value valid low left
  have y := encoded_value valid low right
  have eqv : intWord a = intWord b ↔ a = b := by rw [← UInt64.toNat_inj]; omega
  have ltv : intWord a < intWord b ↔ a < b := by rw [UInt64.lt_iff_toNat_lt]; omega
  have lev : intWord a ≤ intWord b ↔ a ≤ b := by rw [UInt64.le_iff_toNat_le]; omega
  rw [eval_eq]
  case dst => exact valid
  case ha => exact range_of_contains valid left
  case hb => cases cmp <;> exact range_of_contains valid right
  cases cmp <;> simp [meaning,IR.Cmp.eval,eqv,ltv,lev] <;> split <;> rfl

end ViveProofs.Arithmetic
