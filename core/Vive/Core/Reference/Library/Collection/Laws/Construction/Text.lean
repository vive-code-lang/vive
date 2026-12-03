-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Laws.Construction.Model

/-! A byte sequence retains its logical capacity while its backing
    rounds up to the least multiple of eight. A fixed-row vector
    requests exactly the representable product of width and count. -/
namespace Vive.Core.Reference.Library.Collection

namespace Construction
open Laws
namespace Text

def max := 2^63-1
def alignUp (n : Nat) := (n+7)/8*8
theorem least (n : Nat) : n≤alignUp n ∧ alignUp n % 8=0 ∧ ∀ k≥n, k%8=0 → alignUp n ≤ k := by
  unfold alignUp
  refine ⟨by omega,by omega,?_⟩
  intro k h h'
  omega
private theorem mask (x : Nat) (h : x<2^64) : (x &&& 18446744073709551608)=x/8*8 := by
  have bound : x/8 < 2^61 := by omega
  have div : (x &&& 18446744073709551608)/8=x/8 := by
    rw [show 8=2^3 by decide,Nat.and_div_two_pow]
    change x/8 &&& (2^61-1)=x/8
    exact Nat.and_two_pow_sub_one_of_lt_two_pow bound
  have mod : (x &&& 18446744073709551608)%8=0 := by
    rw [show 8=2^3 by decide,Nat.and_mod_two_pow]
    change x%8 &&& 0 = 0; simp
  omega
theorem plus {r : Input} (h : index r n ≤ max) : index r (padded n)=index r n + 7 := by
  apply Laws.add
  change index r n+7<2^64; unfold max at h; omega
theorem aligned {r : Input} (h : index r n ≤ max) : index r (align n)=alignUp (index r n) := by
  have masked : index r (align n)=index r (padded n) &&& 18446744073709551608 := by
    unfold align index evaluate
    change (Adapter.Formula.evalWith _ _ (Adapter.Formula.binary .band _ _)).toNat = _
    rw [Adapter.Formula.evalWith_binary,IR.Bin.eval,UInt64.toNat_and]; rfl
  rw [masked,mask (index r (padded n)) (evaluate r (padded n)).toNat_lt,plus h]; rfl

def logical (r : Input) (empty : Bool) := if empty then 0 else capacity r
def before (r : Input) (empty : Bool) : List (Option Value) := if empty then [] else [word (r.scalar "capacity")]
def owner (n : Nat) := Value.record [.buffer (alignUp n) #[],.word n.toUInt64]
def expected (r : Input) (text empty : Bool) : Plan :=
  let n := logical r empty
  let a := before r empty
  ⟨(a++[none]).toArray,(a++[some (boxed text (owner n))]).toArray,if n ≤ max then some [⟨.buffer,alignUp n⟩] else none⟩
theorem logical_eq (r : Input) (empty) : index r (cap empty)=logical r empty := by cases empty <;> rfl
private theorem create_eq (r : Input) (text empty) (h : logical r empty≤max) :
    (create text empty).spec r=(expected r text empty).spec r := by
  have eq : index r (align (cap empty))=alignUp (logical r empty) := by rw [aligned (by rwa [logical_eq]),logical_eq]
  have w : (logical r empty).toUInt64 = evaluate r (cap empty) := by rw [←logical_eq]; simp [index]
  unfold create; rw [Bundle.exact]
  simp only [Plan.spec,expected,h,↓reduceIte,Bundle.transaction,Bundle.orders,Bundle.Want.order,List.map_cons,List.map_nil,eq]
  cases empty <;> simp [owner,record,cap,interpret,args,inputs,before,fill,logical,capacity,Construction.width,index,
    alignUp,Kind.fresh] at eq ⊢ <;> rw [eq] <;> rfl
theorem exact (r : Input) (text empty) : (init text empty).spec r=(expected r text empty).spec r := by
  cases empty
  · change (Contract.mk _ (check width (create text false).result _)).spec r = _
    unfold check; rw [conditional]
    have limit_ : index r limit=max := rfl
    have logical_ : logical r false = index r width := rfl
    by_cases h : index r width ≤ max
    · have q := plus h
      simp only [Laws.lt,limit_,decide_eq_true_eq,Nat.not_lt.mpr h,↓reduceIte]
      rw [conditional]
      simp only [Laws.le,q,decide_eq_true_eq,Nat.le_add_right,↓reduceIte]
      exact create_eq r text false h
    · simp [limit_,Nat.lt_of_not_ge h,expected,Plan.spec,logical_,h,args,inputs,before,interpret,fill]; rfl
  · exact create_eq r text true (Nat.zero_le _)
end Text

namespace Row
def product (r : Input) := index r row*index r width
def shape_ (r : Input) := Value.record [.word (r.scalar "rowWidth")]
def expected (r : Input) : Plan :=
  let cap := word (r.scalar "capacity")
  let qty := product r
  let out := Value.record [.buffer qty #[],shape_ r,.word 0]
  ⟨#[some (shape_ r),cap,none],#[none,cap,some out],if qty<2^64 then some [⟨.buffer,qty⟩] else none⟩
theorem bound (r : Input) : Question.test r (.cmp .eq (Adapter.Formula.binary .mulHi row width) 0)=decide (product r < 2^64) := by
  have lt : product r < 2^64 * 2^64 := Nat.mul_lt_mul_of_lt_of_lt (evaluate r row).toNat_lt (evaluate r width).toNat_lt
  have high : index r (Adapter.Formula.binary .mulHi row width) = product r / 2^64 := by
    unfold index evaluate
    rw [Adapter.Formula.evalWith_binary,IR.Bin.eval,UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by decide)).mpr lt)
  simp only [Laws.eq,high,atZero]
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
theorem exact (r : Input) : init.spec r=(expected r).spec r := by
  rw [init,conditional,bound]
  by_cases h : product r < 2^64
  · have eq : index r cells=product r := multiply h
    simp only [h,decide_true,↓reduceIte,expected,Plan.spec]
    change create.spec r = _
    rw [create,Bundle.exact]
    simp [Bundle.transaction,Bundle.orders,Bundle.Want.order,interpret,eq,Kind.fresh,args,shape_,out,shape]; rfl
  · simp [h,expected,Plan.spec,interpret,args,shape,shape_]; rfl
end Row
end Construction

end Vive.Core.Reference.Library.Collection
