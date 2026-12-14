-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Hole.Scheme
import Vive.Core.Reference.Library.WordDeque.Hole.Batch.Arithmetic
import Vive.Core.Reference.Library.WordDeque.Hole.Batch.Actions

/-! Verify both workers selected by the supplied shift_hole. Read the
    cutoff from the body. In a ring of at most two slots the two strides
    can coincide, so such trips take the adjacent-move worker. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Hole
open Adapter

private theorem stopped (x : Input α k) : IR.Cmp.eq.eval x.val.count.toUInt64 0 = !k.active := by
  have eq : decide (x.val.count ≠ 0) = k.active := x.property
  rw [isZero x.val.fit]; simpa using congrArg Bool.not eq

private theorem move (x : Input α k) (more : k.active) (f : Frame)
    (src : f.object? i = some false) (a : f.number? first = some (.ref .next)) (b : f.number? dest = some (.ref .hole)) :
    runOp policy ((env k x).slots f) m (.smove i first i dest) =
      .ok ⟨true,(env k x).slots (f.set! i (.object true)),m⟩ := by
  let t := x.val
  obtain ⟨_,to_,adj⟩ := t.toward (running x more)
  have src_ : Image.Holds ((env k x).slots f) i (t.v.hole t.first) := .inl ((env k x).held src)
  have lhs : t.neighbor < t.v.cap := Nat.lt_of_le_of_lt to_ t.spare
  have rhs : t.first < t.v.cap := Nat.lt_of_le_of_lt t.src t.spare
  have v : t.v.Valid := t.r.valid
  have left : Image.Address ((env k x).slots f) first (t.v.pos t.neighbor) := ⟨_,(env k x).arg a,v.physical_word lhs⟩
  have right : Image.Address ((env k x).slots f) dest (t.v.pos t.first) := ⟨_,(env k x).arg b,v.physical_word rhs⟩
  have live := v.neighbor_live t.spare t.src to_ adj
  rw [src_.move left right (v.position lhs) (v.position rhs) live (v.vacancy_at rhs),
    v.moving_hole rhs lhs adj,Env.put]; rfl

private def reader [DecidableEq Instr] (p : Checked) (k : Phase) : Reader (env (α:=α) k) p where
  worker := if h : k.active then Wrap.worker (.ref .sum) (.ref .size) (.ref .next)
    (fun x => x.val.wrap (running x h)) else fun _ _ _ => none
  primitive op f m := match op with
    | .smove i a j b =>
      if h : k.active ∧ i = j ∧ f.object? i = some false ∧ f.number? a = some (.ref .next) ∧ f.number? b = some (.ref .hole) then
        some ⟨true,f.set! i (.object true),m,fun x => by
          obtain ⟨more,rfl,src,left,right⟩ := h; exact move x more f src left right⟩ else none
    | _ => none
  compare op a b := match op,a,b with
    | .eq,.ref .count,.lit n =>
      if h : n = 0 then some ⟨!k.active,fun x => by subst n; exact stopped x⟩ else none
    | _,_,_ => none
  calculate op a b := match op,a,b with
    | .add,.ref .hole,.ref .step => some ⟨.ref .sum,fun _ => (UInt64.ofNat_add ..).symm⟩
    | .sub,.ref .count,.lit n =>
      if h : k.active ∧ n = 1 then
        some ⟨.ref .left,fun x => by obtain ⟨more,rfl⟩ := h; exact word_sub (Nat.pos_of_ne_zero (running x more))⟩ else none
    | _,_,_ => none

private def checker [DecidableEq Instr] (p : Checked) : Flow.Check (scheme (α:=α)) p where
  all := [⟨false,false⟩,⟨false,true⟩,⟨true,false⟩,⟨true,true⟩]
  covers := by rintro ⟨_ | _,_ | _⟩ <;> decide
  reader := reader p
  sound := sound

structure Certificate (p : Checked) (proc : CheckedProc) (α : Type := UInt64) [Resident α] where
  cost : Cost
  shifts : ∀ x : Trip α,
    Returns p x.r.policy (cost.bound x.count) (Machine.frame proc x.args) x.r.mem true x.output x.r.mem

private def adjacent? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) : Option (Certificate p proc α) :=
  if vacant : VacantLocals proc 1 then do
    let proof ← (checker (α:=α) p).certify? proc
    let cost : Cost := ⟨proof.rate,proof.rate⟩
    return ⟨cost,fun x => by
      rw [Machine.frame,entry_vacant_locals vacant,show cost.bound x.count=proof.rate*(x.count+1) by
        simp [cost,Cost.bound,Nat.mul_add,Nat.add_comm]]
      exact proof.runs (pick false x)⟩
  else none

namespace Batch
private def paths (p : Checked) : Cases (fun x : Long α => x.val.spec) Route Mark Site p where
  all := [⟨false,false⟩,⟨false,true⟩,⟨true,false⟩,⟨true,true⟩]
  covers := by rintro ⟨_ | _,_ | _⟩ <;> decide
  classify := classify
  world _ := env
  pattern _ := pattern
  meaning _ x := meaning (trip x)
  reader s := { compare := compare s, calculate := calculate s, primitive := movement s }

abbrev Cutoff := {k : UInt64 // 2 ≤ k.toNat}
def short (k : Cutoff) (x : Trip α) := decide (x.count < k.val.toNat)
abbrev Choice (α : Type) [Resident α] (k : Cutoff) := Sample (short (α:=α) k)
abbrev world (x : Choice α k yes) := values x.val
private def longer (x : Choice α k false) : Long α :=
  ⟨x.val,Nat.le_trans k.property (Nat.le_of_not_lt (of_decide_eq_false x.property))⟩
private theorem selected (x : Choice α k yes) : IR.Cmp.lt.eval x.val.count.toUInt64 k.val = yes := by
  rw [show k.val = k.val.toNat.toUInt64 from UInt64.ofNat_toNat.symm,cmp_lt x.val.fit (UInt64.toNat_lt k.val)]
  exact x.property

private def result (cost : Cost)
    (ok : ∀ x : Choice α k yes, x.val.spec.runs p q (cost.bound x.val.count)) :
    Summary (world (α:=α) (k:=k) (yes:=yes)) p (entry world q pattern.args) m :=
  ⟨true,pattern.out,m,cost,false,fun x => by
    have run := ok x
    rw [←meaning x.val] at run
    exact run,by intro h; contradiction⟩

private def worker [DecidableEq Instr] (p : Checked) (k : Cutoff) (yes : Bool) :
    Summarize (world (α:=α) (k:=k) (yes:=yes)) p := fun q f m => do
  if h : f = pattern.args then
    match yes with
    | true =>
      let c ← adjacent? (α:=α) p q
      let limit := k.val.toNat-1
      return h ▸ result (m:=m) ⟨c.cost.bound limit,0⟩ (fun x => by
        have small : x.val.count < k.val.toNat := of_decide_eq_true x.property
        have enough := c.cost.mono (show x.val.count ≤ limit by unfold limit; omega)
        exact (c.shifts x.val).extend (by simpa only [Cost.bound,Nat.zero_mul,Nat.add_zero] using enough))
    | false =>
      let c ← (paths (α:=α) p).certify? q
      return h ▸ result (m:=m) c.cost (fun x => c.executes (longer x))
  else none

private def reader [DecidableEq Instr] (p : Checked) (k : Cutoff) (yes : Bool) :
    Reader (world (α:=α) (k:=k) (yes:=yes)) p where
  worker := worker p k yes
  compare op a b := match op,a,b with
    | .lt,.ref .count,.lit n =>
      if h : n = k.val then some ⟨yes,fun x => by subst n; exact selected x⟩ else none
    | _,_,_ => none

private def choices [DecidableEq Instr] (p : Checked) (k : Cutoff) : Cases (Trip.spec (α:=α)) Bool Mark Site p where
  all := [false,true]
  covers := by rintro (_ | _) <;> decide
  classify := short k
  world _ := world
  pattern _ := pattern
  meaning _ x := meaning x.val
  reader := reader p k

end Batch

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) : Option (Certificate p proc α) := do
  let i ← proc.code[0]?
  let .step (.cmp .lt _ (.lit k)) _ _ := i | none
  if h : 2 ≤ k.toNat then
    let c ← (Batch.choices (α:=α) p ⟨k,h⟩).certify? proc
    return ⟨c.cost,c.executes⟩
  else none

end Hole
end Vive.Core.Reference.Library.WordDeque
