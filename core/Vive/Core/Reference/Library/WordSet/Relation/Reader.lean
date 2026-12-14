-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Relation.Probe

/-! Read both lengths and certify the chosen walk. Distinct keys
    justify the early subset rejection. Disjointness permits swapping
    operands to walk the set with fewer residents. -/
namespace Vive.Core.Reference.Library.WordSet.Relation
open Adapter
variable {K : Type} [Key K] [QueryKey K] [DecidableEq K]
private def big (x : Pair K) := decide (x.right.len<x.left.len)
variable (K) in
private abbrev Input := Sample (big (K:=K))
private def order (x : Pair K) (b : Bool) := if b then x.swap else x
private def want (q : Query) := decide (q=.subset)
private def visit (q : Query) (b) (x : Input K b) : Visit K := ⟨order x.val b,want q⟩
private def active (q : Query) (b : Bool) := q=.disjoint ∨ q=.subset ∧ b=false
private instance (q) (b) : Decidable (active q b) := inferInstanceAs (Decidable (_ ∨ _ ∧ _))

private theorem weight (q b) (x : Input K b) : (visit q b x).units ≤ x.val.units := by
  have h : decide (x.val.right.len<x.val.left.len)=b := x.property
  apply Nat.le_trans (Visit.bound _ ?_)
  · cases b
    · exact Nat.le_refl _
    · exact Nat.le_of_eq x.val.units_swap
  · cases b
    · exact Nat.le_of_not_gt (of_decide_eq_false h)
    · exact Nat.le_of_lt (of_decide_eq_true h)
private theorem agrees [Laws K] (x : Pair K) (act : active q b) : (order x b).all (want q)=answer x q := by
  rcases act with rfl | ⟨rfl,rfl⟩
  · cases b
    · rfl
    · exact reversed _
  · rfl

private inductive Mark where | size (right : Bool) | result deriving DecidableEq
private abbrev Slot := Symbol Mark Bool
private abbrev Frame := Template Mark Bool
private def view (b : Bool) : Slot := .object b
private def size (b : Bool) : Slot := .word (.ref (.size b))
private def result : Slot := .word (.ref .result)
variable (K) in
private def world (q : Query) (b : Bool) (x : Input K b) : Env Mark Bool where
  scalar
    | .size r => (order x.val r).left.len.toUInt64
    | .result => Read.flag (answer x.val q)
  object r := .reference (order x.val r).left.owner
  policy := x.val.policy
  memory _ := x.val.mem
  units := x.val.units
private def frame (rev : Bool) (w : Slot) : Frame := #[view rev,view (!rev),w]
private def pattern (q : Query) (b : Bool) : Pattern Mark Bool :=
  ⟨frame false .vacant,true,frame false (if q=.subset ∧ b then .word (.lit 0) else result),0⟩
private theorem meaning [Laws K] (q b) (x : Input K b) : (pattern q b).eval (world K q b x)=spec q x.val := by
  cases q <;> cases b <;> try rfl
  have no := cannotFit x.val (of_decide_eq_true x.property)
  unfold spec answer; rw [no]; rfl

private def count (rev : Bool) (w : Slot) : Frame := #[view rev,w]
private def measure (rev : Bool) (x : Pair K) : Request K :=
  ⟨(order x rev).left,(order x rev).leftOK,default,x.mem,x.policy⟩
private theorem small (rev : Bool) (x : Pair K) : (measure rev x).t.top ≤ x.units :=
  Nat.le_trans (by cases rev <;> first | exact Nat.le_max_left .. | exact Nat.le_max_right ..) (Nat.le_add_right ..)
private def readSize [Laws K] (q b rev) (c : Implementation (Read.spec (K:=K) .len) p proc) :
    Summary (world K q b) p (entry (world K q b) proc (count rev .vacant)) 0 :=
  ⟨true,count rev (size rev),0,c.cost,false,fun x => by
    exact (c.executes (measure rev x.val)).extend (c.cost.mono (Nat.le_trans (Request.bound (measure rev x.val).valid default Laws.empty) (small rev x.val))),by intro n;contradiction⟩

private def scanFrame (q : Query) (b : Bool) (w : Slot) : Frame :=
  #[view b,view (!b),size b,.word (.lit (Read.flag (want q))),w]
private def check [Laws K] (q b) (ok : active q b) (c : Implementation (Visit.spec (K:=K)) p proc) :
    Summary (world K q b) p (entry (world K q b) proc (scanFrame q b .vacant)) 0 :=
  ⟨true,scanFrame q b result,0,c.cost,false,fun x => by
    have run := (c.executes (visit q b x)).extend (c.cost.mono (weight q b x))
    have e : (visit q b x).toPair.all (visit q b x).want=answer x.val q := agrees x.val ok
    unfold Visit.spec at run
    rw [e] at run
    cases b <;> exact run,by intro n;contradiction⟩
private def worker [Laws K] [Hash.Select K] [Find.Compare K] (q b) (p : Checked) : Summarize (world K q b) p := fun proc f m => do
  for rev in [false,true] do
    if h : f=count rev .vacant ∧ m=0 then
      let c ← Read.certify? .len p proc
      return h.1 ▸ h.2 ▸ readSize q b rev c
  if h : f=scanFrame q b .vacant ∧ m=0 ∧ active q b then
    let c ← Walk.certify? (K:=K) p proc
    return h.1 ▸ h.2.1 ▸ check q b h.2.2 c
  none

private theorem compare (x : Input K b) :
    IR.Cmp.lt.eval x.val.right.len.toUInt64 x.val.left.len.toUInt64=b := by
  have l := Nat.lt_of_le_of_lt x.val.src.inside (cap_fit x.val.src.fits)
  have r := Nat.lt_of_le_of_lt x.val.dst.inside (cap_fit x.val.dst.fits)
  simp only [IR.Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' l,UInt64.toNat_ofNat_of_lt' r]
  exact x.property
private def paths [Laws K] (q) (p : Checked) (calls : (b : Bool) → Summarize (world K q b) p) :
    Cases (spec (K:=K) q) Bool Mark Bool p :=
  ⟨[false,true],by decide,big,world K q,pattern q,meaning q,fun b => {
    worker := calls b
    compare f x y := match f,x,y with
      | .lt,.ref (.size true),.ref (.size false) => some ⟨b,compare⟩
      | _,_,_ => none }⟩
private def primary? [Laws K] [Hash.Select K] [Find.Compare K] (q) (p : Checked) (proc : CheckedProc) : Option (Implementation (spec (K:=K) q) p proc) :=
  (paths q p (fun b => worker q b p)).certify? proc
private def reverseCall (b) (c : Implementation (spec (K:=K) .subset) p proc) :
    Summary (world K .superset b) p (entry (world K .superset b) proc (frame true .vacant)) 0 :=
  ⟨true,frame true result,0,c.cost,false,fun x => by
    exact (c.executes x.val.swap).extend (c.cost.mono (Nat.le_of_eq x.val.units_swap)),by intro n;contradiction⟩
private def reverse [Laws K] [Hash.Select K] [Find.Compare K] (p : Checked) (b) : Summarize (world K .superset b) p := fun proc f m => do
  if h : f=frame true .vacant ∧ m=0 then
    let c ← primary? .subset p proc
    return h.1 ▸ h.2 ▸ reverseCall b c
  none
def certify? [Laws K] [Hash.Select K] [Find.Compare K] (q : Query) (p : Checked) (proc : CheckedProc) : Option (Implementation (spec (K:=K) q) p proc) :=
  match q with
  | .superset => (paths .superset p (reverse p)).certify? proc
  | other => primary? other p proc

end Vive.Core.Reference.Library.WordSet.Relation
