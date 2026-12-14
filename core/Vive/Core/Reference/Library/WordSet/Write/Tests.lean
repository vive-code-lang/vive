-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Write.Assemble
import Vive.Core.Reference.Library.WordSet.Rehash.Tests

/-! The initial branches select duplicate, hole, spare slot,
    or growth. After a rehash the first link is recomputed
    with the new mask before the new key is installed. -/
namespace Vive.Core.Reference.Library.WordSet.Write
variable {K : Type} [Key K] [QueryKey K] [DecidableEq K]

open Adapter
variable {k : Path true}
private theorem carry (c : Path false) (x : Group K c) :
    IR.Cmp.le.eval x.val.t.len.toUInt64 (need x.val).toUInt64 = !c.carry :=
  (addition_fits (Nat.lt_of_le_of_lt x.val.valid.inside (cap_fit x.val.valid.fits)) x.val.additional.toNat_lt).trans (carries (follows x))
private theorem hole (x : Group K k) (no : k.dup=false) :
    IR.Cmp.eq.eval (x.val.t.links vacant) 0 = !k.reuse := by
  have h := reusable (follows x) no
  have e := Rehash.free_ x.val.t x.val.valid
  apply Bool.eq_iff_iff.mpr
  simp only [IR.Cmp.eval,beq_iff_eq,e]
  cases v : k.reuse <;> simp_all
private theorem full (x : Group K k) (no : k.dup=false) (free : k.reuse=false) :
    IR.Cmp.le.eval x.val.t.cap.toUInt64 x.val.t.top.toUInt64 = k.ready := by
  have fit := cap_fit x.val.valid.fits
  have top := Nat.lt_of_le_of_lt x.val.valid.extent fit
  have eq : IR.Cmp.le.eval x.val.t.cap.toUInt64 x.val.t.top.toUInt64=decide (x.val.t.cap≤x.val.t.top) := cmp_le fit top
  rw [eq]; apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]; exact exhausted (follows x) no free
def compare : (b : Bool) → (k : Path b) → (op : IR.Cmp) → (a c : Number Mark) → Option (Comparison (env K k) op a c)
  | false,k,.le,.ref .len,.ref .need => some ⟨!k.carry,carry k⟩
  | true,k,.eq,.ref (.free false),.lit n =>
    if h : n=0 ∧ k.dup=false then some ⟨!k.reuse,fun x => by obtain ⟨rfl,no⟩ := h; exact hole x no⟩ else none
  | true,k,.le,.ref .cap,.ref (.top false) =>
    if h : k.dup=false ∧ k.reuse=false then some ⟨k.ready,fun x => full x h.1 h.2⟩ else none
  | _,_,_,_,_ => none
private theorem start_ (x : Group K k) (h : k.issued) :
    Key.digest x.val.query &&& mask (src x).cap = ((addr x).offset (src x).cap).toUInt64 := by
  change _ = ((Supply.address (src x) x.val.key k.issued).offset (src x).cap).toUInt64
  rw [h,←x.val.digest]
  exact (bucket_word (src x).cap x.val.key).symm
private theorem predecessor (x : Group K k) (yes : k.adds) (old : k.reuse) :
    IR.Bin.sub.eval ((src x).links vacant) 1 = (Supply.index (src x)).toUInt64 := by
  rw [Supply.free_some (sound x) ((space x yes).holes.mpr old)]
  simp [IR.Bin.eval,encode]
private theorem size_ (c : Nat) : mask c+1=(dirs c).toUInt64 := by simp [mask]
private theorem wide (x : Group K k) (h : k.adds) :
    (dirs (src x).cap).toUInt64+(env K k x).scalar (index k)=(dirs (src x).cap+Supply.index (src x)).toUInt64 := by
  rw [index_ x h]; exact (UInt64.ofNat_add ..).symm
private theorem plus (x : Group K k) (h : k.adds) : (env K k x).scalar (index k)+1=encode (Supply.index (src x)) := by
  rw [index_ x h]; exact (UInt64.ofNat_add ..).symm

private def step (k : Path true) (yes : k.adds) (op : IR.Bin) (a b : Number Mark) : Option (Calculation (env K k) op a b) :=
  match op,a,b with
  | .band,.ref .hash,.ref (.mask q) =>
    if h : q=k.issued ∧ k.issued then some ⟨.ref .ptr,fun x => by obtain ⟨rfl,t⟩ := h; exact start_ x t⟩ else none
  | .sub,.ref (.free q),.lit n =>
    if h : q=k.issued ∧ n=1 ∧ k.reuse then some ⟨.ref .slot,fun x => by obtain ⟨rfl,rfl,t⟩ := h; exact predecessor x yes t⟩ else none
  | .add,.ref (.mask q),.lit n =>
    if h : q=k.issued ∧ n=1 then some ⟨.ref .dirs,fun _ => by obtain ⟨rfl,rfl⟩ := h; exact size_ _⟩ else none
  | .add,.ref .dirs,.ref q =>
    if h : q=index k then some ⟨.ref .addr,fun x => by subst q; exact wide x yes⟩ else none
  | .add,.ref q,.lit n =>
    if h : q=index k ∧ n=1 then some ⟨.ref .link,fun x => by obtain ⟨rfl,rfl⟩ := h; exact plus x yes⟩ else none
  | _,_,_ => none

def calculate : (b : Bool) → (k : Path b) → (op : IR.Bin) → (a c : Number Mark) → Option (Calculation (env K k) op a c)
  | false,_,.add,.ref .len,.ref .increment => some ⟨.ref .need,fun x => by
    change x.val.t.len.toUInt64+x.val.additional=(x.val.t.len+x.val.additional.toNat).toUInt64; simp⟩
  | true,k,op,a,c => if yes : k.adds then step k yes op a c else none
  | _,_,_,_,_ => none

end Vive.Core.Reference.Library.WordSet.Write
