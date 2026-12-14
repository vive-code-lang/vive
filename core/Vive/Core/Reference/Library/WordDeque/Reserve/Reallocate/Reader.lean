-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Reserve.Reallocate.Primitives

/-! Verify the reallocator’s exact choice of physical run, including
    the tie broken by the exact-size flag, and the returned frame. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Reserve
open Adapter

namespace Reallocate

private theorem wrap (x : Ready α s) : IR.Cmp.lt.eval x.val.ring.high.toUInt64 x.val.ring.len.toUInt64 = s.mode.wrap :=
  (cmp_lt (fits x.val .high) (fits x.val .len)).trans (congrArg Tests.wrap x.mode)
private theorem narrow (x : Ready α s) : IR.Cmp.lt.eval x.val.ring.low.toUInt64 x.val.ring.high.toUInt64 = !s.mode.wide := by
  have h : decide (x.val.ring.high ≤ x.val.ring.low) = s.mode.wide := congrArg Tests.wide x.mode
  refine (cmp_lt (fits x.val .low) (fits x.val .high)).trans ?_
  change decide (x.val.ring.low < x.val.ring.high) = !s.mode.wide
  simp only [←h,←decide_not,Nat.not_le]
private theorem tie (x : Ready α s) : IR.Cmp.eq.eval x.val.ring.low.toUInt64 x.val.ring.high.toUInt64 = s.mode.tie :=
  (equals (fits x.val .low) (fits x.val .high)).trans (congrArg Tests.tie x.mode)
private theorem room (x : Ready α s) : IR.Cmp.le.eval x.val.ring.low.toUInt64 x.val.extra.toUInt64 = s.mode.room :=
  (cmp_le (fits x.val .low) (fits x.val .extra)).trans (congrArg Tests.room x.mode)
private theorem count (x : Ready α s) (h : s.mode.wrap) :
    x.val.ring.len.toUInt64-x.val.ring.high.toUInt64 = x.val.ring.low.toUInt64 := by
  have yes : decide x.val.ring.wraps = true := (congrArg Tests.wrap x.mode).trans h
  exact word_sub (Nat.le_of_lt (of_decide_eq_true yes))

private def reader (p : Checked) (s : Case) : Reader (env (α:=α) (s:=s)) p where
  primitive := primitive s
  compare op a b := match op,a,b with
    | .lt,.ref .high,.ref .len => some ⟨s.mode.wrap,wrap⟩
    | .lt,.ref .low,.ref .high => some ⟨!s.mode.wide,narrow⟩
    | .eq,.ref .low,.ref .high => some ⟨s.mode.tie,tie⟩
    | .le,.ref .low,.ref .extra => some ⟨s.mode.room,room⟩
    | _,_,_ => none
  calculate op a b := match op,a,b with
    | .sub,.ref .cap,.ref .head => some ⟨.ref .high,fun x => word_sub x.val.r.valid.head_le⟩
    | .sub,.ref .len,.ref .high => if h : s.mode.wrap then some ⟨.ref .low,fun x => count x h⟩ else none
    | .sub,.ref .newCap,.ref .cap => some ⟨.ref .extra,fun x => word_sub (Nat.le_of_lt x.val.valid.more)⟩
    | .add,.ref .head,.ref .extra => some ⟨.ref .dst,fun _ => (UInt64.ofNat_add ..).symm⟩
    | _,_,_ => none

private def both (f : Bool → List Case) := f false ++ f true
private def cases_ (p : Checked) : Cases (Input.spec (α:=α)) Case Mark State p where
  all := both fun a => both fun b => both fun c => both fun d => both fun e => both fun ok => [⟨⟨a,b,c,d,e⟩,ok⟩]
  covers := by rintro ⟨⟨_ | _,_ | _,_ | _,_ | _,_ | _⟩,_ | _⟩ <;> decide
  classify := classify
  world _ := env
  pattern := pattern
  meaning := meaning
  reader := reader p

abbrev Certificate (p : Checked) (q : CheckedProc) (α : Type := UInt64) [Resident α] := Implementation (Input.spec (α:=α)) p q
def certify? (p : Checked) (q : CheckedProc) : Option (Certificate p q α) := (cases_ p).certify? q

end Reallocate

end Reserve

end Vive.Core.Reference.Library.WordDeque
