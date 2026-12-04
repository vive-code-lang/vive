-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Representation.Formula

/-! A layout equation depends only on the stored layouts read
    through its own fields. These equations determine the final
    table uniquely on an acyclic declaration graph. -/
namespace ViveProofs.Surface.Layout.Representation
open Vive.Surface Vive.Surface.Layout Vive.Surface.Layout.Values Order

structure Reads (e f : TypeEnv) (t : Ty) : Prop where
  width : slots e.layouts t = slots f.layouts t
  owners : e.ownerCount t = f.ownerCount t
  product : e.hasRecord t = f.hasRecord t

theorem reads (shape : valueTypes e = valueTypes f) (t : Ty)
    (slots_ : ∀ n, Uses t n → e.layouts[n]? = f.layouts[n]?) : Reads e f t := by
  induction t with
  | result a b x y =>
    obtain ⟨u,v,p⟩ := x (fun n m => slots_ _ (uses_result.mpr (.inl m)))
    obtain ⟨w,l,q⟩ := y (fun n m => slots_ _ (uses_result.mpr (.inr m)))
    constructor <;> simp [slots,TypeEnv.ownerCount,TypeEnv.hasRecord,u,v,p,w,l,q]
  | named k =>
    have key := slots_ k (uses_name.mpr rfl)
    have rs := congrArg TypeEnv.records shape
    have ow := congrArg TypeEnv.resources shape
    change e.records = f.records at rs
    change e.resources = f.resources at ow
    constructor <;> simp [slots,TypeEnv.ownerCount,TypeEnv.hasRecord,rs,ow,key]
  | _ => exact ⟨rfl,rfl,rfl⟩

private theorem product_equal {fs : Fields} (same : ∀ t ∈ fs.map Prod.snd, f t = g t) : product f fs = product g fs := by
  unfold product
  apply Array.foldl_rel (r := Eq) rfl
  intro v mem c d eq
  rw [same _ (Array.mem_map.mpr ⟨v,mem,rfl⟩),eq]

private theorem largest_equal {vs : Variants} (same : ∀ t ∈ vs.flatMap Prod.snd, f t = g t) : largest f vs = largest g vs := by
  unfold largest
  apply Array.foldl_rel (r := Eq) rfl
  intro arm mem c d eq
  rw [eq]
  congr 1
  unfold payload
  apply Array.foldl_rel (r := Eq) rfl
  intro t hit p q eq
  rw [same _ (Array.mem_flatMap.mpr ⟨arm,mem,hit⟩),eq]

private theorem any_equal {xs : Array Ty} (same : ∀ t ∈ xs, f t = g t) : xs.any f = xs.any g := by
  apply Bool.eq_iff_iff.mpr
  simp only [Array.any_eq_true']
  constructor <;> rintro ⟨t,m,yes⟩
  · exact ⟨t,m,(same t m).symm.trans yes⟩
  · exact ⟨t,m,(same t m).trans yes⟩

private theorem same_record {fs : Fields} (eq : ∀ t ∈ fs.map Prod.snd, Reads e f t) : record e fs = record f fs := by
  have mk {a b x y : Nat} (width : a = b) (owners : x = y) :
      ValueLayout.mk (if x = 0 then a else 1) x true = ValueLayout.mk (if y = 0 then b else 1) y true := by
    rw [width,owners]
  exact mk (product_equal fun t mem => (eq t mem).width) (product_equal fun t mem => (eq t mem).owners)

private theorem same_variant {vs : Variants} (eq : ∀ t ∈ vs.flatMap Prod.snd, Reads e f t) : variant e vs = variant f vs := by
  have mk {a b x y : Nat} {l r : Bool} (width : a = b) (owners : x = y) (inside : l = r) :
      ValueLayout.mk (1+a) x l = ValueLayout.mk (1+b) y r := by rw [width,owners,inside]
  exact mk (largest_equal fun t mem => (eq t mem).width) (largest_equal fun t mem => (eq t mem).owners)
    (any_equal fun t mem => (eq t mem).product)

theorem product_formula (rec_ : e.records[k]? = some fs) : formula e k = some (record e fs) := by
  rw [formula,rec_]

theorem variant_formula (no : e.records[k]? = none) (sum : e.sums[k]? = some vs) :
    formula e k = some (variant e vs) := by rw [formula,no,sum];rfl

theorem congruent (shape : valueTypes e = valueTypes f)
    (agree : ∀ t, Member e k t → Reads e f t) : formula e k = formula f k := by
  have rs : f.records[k]? = e.records[k]? := by
    change (valueTypes f).records[k]? = (valueTypes e).records[k]?
    rw [shape]
  have ss : f.sums[k]? = e.sums[k]? := by
    change (valueTypes f).sums[k]? = (valueTypes e).sums[k]?
    rw [shape]
  unfold Member at agree
  cases rec_ : e.records[k]? with
  | some fs =>
    rw [record_members rec_] at agree
    rw [product_formula rec_,product_formula (rs.trans rec_)]
    exact congrArg some (same_record agree)
  | none =>
    cases sum : e.sums[k]? with
    | none => simp [formula,rs,ss,rec_,sum]
    | some vs =>
      rw [variant_members rec_ sum] at agree
      rw [variant_formula rec_ sum,variant_formula (rs.trans rec_) (ss.trans sum)]
      exact congrArg some (same_variant agree)

theorem formula_update (key : Vertex e n) (fresh : n ∉ e.layouts) (ready : Available e e.layouts k) :
    formula (install e n) k = formula e k := by
  symm
  apply congruent (e := e) (f := install e n) rfl
  intro t hit
  apply reads (e := e) (f := install e n) rfl
  intro m use_
  have ne : n ≠ m := fun eq => fresh (ready n (depends hit (eq.symm ▸ use_) key))
  simp [install,Std.HashMap.getElem?_insert,ne]

theorem Satisfies.unlisted (h : Satisfies e) (miss : ¬Vertex e k) : e.layouts[k]? = none := by
  rw [h k,formula_none]
  exact miss

theorem Satisfies.unique (h : Satisfies e) (h' : Satisfies f) (shape : valueTypes e = valueTypes f)
    (finite : WellFounded (Dependency e)) (k : String) : e.layouts[k]? = f.layouts[k]? := by
  induction k using finite.induction with
  | h k ih =>
    rw [h k,h' k]
    apply congruent shape
    intro t member
    apply reads shape
    intro n use_
    by_cases key : Vertex e n
    · exact ih _ (depends member use_ key)
    have other : ¬Vertex f n := by
      change ¬Vertex (valueTypes f) n
      rw [←shape]
      exact key
    rw [h.unlisted key,h'.unlisted other]

end ViveProofs.Surface.Layout.Representation
