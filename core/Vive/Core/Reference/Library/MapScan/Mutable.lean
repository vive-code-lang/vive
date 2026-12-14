-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapScan.Edit
import Vive.Core.Reference.Library.MapScan.Symbols
import Vive.Core.Reference.Library.MapEntry
import Vive.Core.Reference.Library.WordMap.Placement

/-! A mutable iterator visits buckets in increasing order. Its physical
    position wraps to zero when the last bucket is restored. The remaining
    count is then zero, so no visited pair can be selected again. -/
namespace Vive.Core.Reference.Library.MapScan.Mutable
structure Cursor extends Request where
  layout : WordMap.Layout t.width
  mask : t.mask=WordMap.mask t.width
  bound : start.toNat≤t.width

namespace Cursor
def at_ (x : Cursor) := if x.start.toNat=x.t.width then 0 else x.start
def state (x : Cursor) : MapEntry.Request := ⟨x.t,x.at_,x.pair,x.policy,x.mem,x.remaining.toUInt64⟩
def token (x : Cursor) := MapEntry.wrap true x.state.cursor
def offer (x : Cursor) (v : Value) : MapEntry.Request :=
  ⟨x.t.put x.pos none,x.pos.toUInt64,{x.pair with value:=v},x.policy,x.mem,x.advance.remaining.toUInt64⟩
def visit (x : Cursor) := (x.offer x.pair.value).ticket (.scan true)
def fresh (x : Cursor) : Cursor := {x with start:=0,bound:=Nat.zero_le _}
theorem opened (x : Cursor) :
    (MapEntry.spec (.begin_ true) x.state).out=#[none,some x.fresh.token] := by
  have z : x.fresh.at_=0 := by unfold at_;split <;> rfl
  unfold token state;rw [z];rfl
theorem closed (x : Cursor) : (MapEntry.spec (.finish true) x.state).out=#[none,some x.t.owner] := rfl
theorem active {x : Cursor} (h : x.hit.isSome) : x.at_=x.start := by
  have inside := x.found h
  unfold at_;rw [if_neg (by omega)]
def resume (x : Cursor) (h : x.hit.isSome) (v : Value) : Cursor where
  toRequest := {x.advance with t:=x.t.put x.pos (some {x.pair with value:=v})}
  layout := by rw [Table.put_width];exact x.layout
  mask := by rw [Table.put_width];exact x.mask
  bound := by
    rw [Request.next_start x.toRequest h,Table.put_width]
    exact (x.found h).2

variable {x : Cursor}
theorem rest (h : x.hit.isSome) (v) : (x.resume h v).items=x.advance.items := by
  have lt : x.pos<x.advance.start.toNat := by rw [x.next_start h];omega
  exact Table.later x.t _ lt
theorem suffix (h : x.hit.isSome) (v) : x.items=x.pair::(x.resume h v).items := by
  rw [rest,x.toRequest.suffix,x.entry h];rfl
theorem unchanged (h : x.hit.isSome) : (x.resume h x.pair.value).t=x.t :=
  Table.unchanged (x.entry h)

theorem restored (h : x.hit.isSome) (v : Value) :
    let r := MapEntry.spec (.restore (.scan true)) (x.offer v)
    r.args=#[some x.visit,some v,none] ∧ r.ok ∧ r.out=#[none,none,some (x.resume h v).token] := by
  let y := x.resume h v
  have free : (x.offer v).free := by
    simp only [MapEntry.Request.free,offer,x.index_word,Table.vacated (x.entry h)]
  have row : (x.offer v).installed=y.t.row := by
    simp only [MapEntry.Request.installed,offer,x.index_word]
    exact Table.restored (x.entry h) _
  have pos : (x.offer v).next=y.at_ := by
    change ((x.pos.toUInt64+1) &&& x.t.mask)=y.at_
    rw [x.mask,WordMap.next_op x.layout (x.found h).2]
    have start : y.start.toNat=x.pos+1 := x.next_start h
    have width : y.t.width=x.t.width := Table.put_width ..
    unfold at_ Cycle.next;rw [start,width];split
    · rfl
    · rw [←start];exact UInt64.ofNat_toNat
  have left : x.advance.remaining=y.remaining := (congrArg List.length (rest h v)).symm
  change _ ∧ _ ∧ _=#[none,none,some y.token]
  simp only [MapEntry.spec,free,if_true,MapEntry.Request.restored,row,pos,token,state,←left]
  exact ⟨rfl,trivial,rfl⟩
end Cursor

def spec (x : Cursor) : Adapter.Call :=
  let args := #[some x.token,none,none]
  let out := if x.hit.isSome then #[none,some x.visit,some x.pair.value] else args
  ⟨args,x.mem,x.policy,0,x.hit.isSome,out,x.mem⟩
end Vive.Core.Reference.Library.MapScan.Mutable
