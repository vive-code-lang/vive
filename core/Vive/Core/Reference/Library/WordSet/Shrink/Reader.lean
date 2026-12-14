-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Shrink.Slots
import Vive.Core.Reference.Library.WordSet.Rehash.Reader
import Vive.Core.Reference.Library.WordSet.Growth.Reader

namespace Vive.Core.Reference.Library.WordSet.Shrink
variable {K : Type} [Key K]

open Adapter
variable {fit : Bool} {s : Status}

private def arg (fit : Bool) : Number Mark := if fit then .lit 0 else .ref .floor
private def amount (fit : Bool) (s : Status) := if s.prefer then arg fit else .ref .len

private theorem floor (x : Group K fit s) : (env K fit s x).number (arg fit)=x.val.floor := by
  cases fit <;> rfl

private theorem needed (x : Group K fit s) (h : s.issued) :
    (env K fit s x).number (amount fit s)=x.val.need.toUInt64 := by
  rw [amount,Request.need,if_pos ((known x).issued.trans h),←(known x).prefer h]
  by_cases lt : x.val.t.len<x.val.floor.toNat
  · simp only [lt,decide_true,↓reduceIte,Nat.max_eq_right (Nat.le_of_lt lt),floor]; simp
  · simp only [lt,decide_false,Bool.false_eq_true,↓reduceIte,Nat.max_eq_left (Nat.le_of_not_gt lt)]; rfl

private def compare (fit : Bool) (s : Status) (op : IR.Cmp) (a b : Number Mark) :
    Option (Comparison (env K fit s) op a b) :=
  match op,a,b with
  | .lt,n,.ref .cap =>
    if e : n=arg fit then some ⟨s.issued,fun x => by
      rw [e,floor]
      change IR.Cmp.lt.eval x.val.floor x.val.t.cap.toUInt64=s.issued
      simp only [IR.Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' (cap_fit x.val.valid.fits)]
      exact (known x).issued⟩ else none
  | .lt,.ref .len,n =>
    if e : n=arg fit ∧ s.issued then some ⟨s.prefer,fun x => by
      rw [e.1,floor]
      change IR.Cmp.lt.eval x.val.t.len.toUInt64 x.val.floor=s.prefer
      have small := Nat.lt_of_le_of_lt (Nat.le_trans x.val.t.length x.val.valid.extent) (cap_fit x.val.valid.fits)
      simp only [IR.Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' small]
      exact (known x).prefer e.2⟩ else none
  | _,_,_ => none

private def plan (fit : Bool) (s : Status) (n : Number Mark) : Structured Mark Data :=
  #[.word n,.word (amount fit s)]

private theorem planSlots (x : Group K fit s) (h : s.issued) (n) :
    (env K fit s x).slots (plan fit s n)=#[word ((env K fit s x).number n),word x.val.plan.need] := by
  change #[word _,word ((env K fit s x).number (amount fit s))] = _
  rw [needed x h]; rfl

private def selectWidth (h : s.issued) (c : Implementation Growth.spec p q) :
    Summary (env K fit s) p (entry (env K fit s) q (plan fit s (.lit 0))) 0 :=
  ⟨true,plan fit s (.ref .width),0,⟨c.cost.fixed,0⟩,false,fun x => by
    have run := c.executes x.val.plan
    have ok : (Growth.spec x.val.plan).ok=true := x.val.suitable.1
    unfold Call.runs at run
    rw [ok] at run
    have eq : Cost.bound ⟨c.cost.fixed,0⟩ (env K fit s x).units=c.cost.bound 0 := by simp [Cost.bound]
    dsimp only
    rw [eq,entry,planSlots x h,planSlots x h]
    exact run,by intro no; contradiction⟩

private def move (b : Bool) : Structured Mark Data :=
  ((fields b).map Payload.symbol).toArray.push (.word (.ref .width))

private def resize (c : Rehash.Worker p q K) :
    Summary (env K fit s) p (entry (env K fit s) q (move false)) 0 :=
  ⟨s.ok,move true,1,c.cost,false,fun x => by
    have run := c.executes x.val.job
    have ok : (Rehash.spec x.val.job).ok=s.ok := (known x).ok
    unfold Call.runs at run
    rw [ok] at run
    exact run,by intro no; contradiction⟩

private def worker [Hash.Select K] (p : Checked) (fit : Bool) (s : Status) : Summarize (env K fit s) p := fun q f m => do
  if h : f=plan fit s (.lit 0) ∧ m=0 ∧ s.issued then
    let c ← Growth.raw? p q
    return h.1 ▸ h.2.1 ▸ selectWidth h.2.2 c
  if h : f=move false ∧ m=0 then
    let c ← Rehash.raw? p q
    return h.1 ▸ h.2 ▸ resize c
  none

private def metric (fit : Bool) (s : Status) : WordDeque.Image.Metrics (model (K:=K) fit s) (.row false) K :=
  ⟨fun x => x.val.t.row,.ref .len,.ref .cap,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

def paths [Hash.Select K] (p : Checked) (fit : Bool) : Cases (spec (K:=K) (fit:=fit)) Status Mark Part p where
  all := [.keep,.resize false false,.resize false true,.resize true false,.resize true true]
  covers := by
    intro k
    cases k with
    | keep => decide
    | resize a b => cases a <;> cases b <;> decide
  classify := classify
  world := env K fit
  pattern := pat fit
  meaning := meaning fit
  reader s := {
    compare := compare fit s
    worker := worker p fit s
    primitive op f m := (metric fit s).effect? op f m <|> structured? (model (K:=K) fit s) op f m }

end Vive.Core.Reference.Library.WordSet.Shrink
