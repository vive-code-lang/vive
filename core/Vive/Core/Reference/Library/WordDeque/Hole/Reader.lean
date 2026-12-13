-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Hole.Scheme

/-! Check the selected shift_hole loop. Its source is always occupied
    and its destination always vacant, so every move succeeds even
    when the path crosses the physical end of the allocation. -/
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
  vacant : VacantLocals proc 1
  proof : Flow.Proof (scheme (α:=α)).invariant p proc

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) : Option (Certificate p proc α) :=
  if h : VacantLocals proc 1 then ((checker p).certify? proc).map (Certificate.mk h) else none

def Certificate.cost (c : Certificate p proc α) : Cost := ⟨c.proof.rate,c.proof.rate⟩
theorem Certificate.shifts (c : Certificate p proc α) (x : Trip α) :
    Returns p x.r.policy (c.cost.bound x.count) (Machine.frame proc x.args) x.r.mem true x.output x.r.mem := by
  rw [Machine.frame,entry_vacant_locals c.vacant,show c.cost.bound x.count=c.proof.rate*(x.count+1) by
    simp [cost,Cost.bound,Nat.mul_add,Nat.add_comm]]
  exact c.proof.runs (pick false x)

end Hole

end Vive.Core.Reference.Library.WordDeque
