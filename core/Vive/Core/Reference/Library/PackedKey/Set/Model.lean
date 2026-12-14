-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerSet.Model
import Vive.Core.Reference.Library.PackedKey.BytesHash.Read
import Vive.Core.Reference.Library.PackedKey.BytesMatch.Read

/-! Byte lookup walks the resident set's chain. The packed query
    determines its home bucket but never acquires an owner. -/
namespace Vive.Core.Reference.Library.PackedKey.Set
open Adapter
abbrev keys := WordSet.Find.keys Key

structure Request where
  r : Query
  t : OwnerSet.Table Key
  valid : OwnerSet.Table.Valid t
  sized : ∀ k∈t.items, k.sized

namespace Request
variable (x : Request)
def base : WordSet.Request Key := ⟨x.t,x.valid,x.r.key,x.r.mem,x.r.policy⟩
def chain := WordSet.Find.probe x.base
def count := ContentKey.units x.r.key
def args (pos idx key : Option Value := none) :=
  #[some (Value.reference x.t.owner),Bytes.view x.r.view,pos,idx,key]
def answer (pos : UInt64) (idx : Option Nat) : Flow.End Slots Memory :=
  ⟨idx.isSome,x.args (if idx.isSome then word pos else none)
    (SetProbe.argIndex idx) (SetProbe.loan x.chain idx),x.r.mem⟩
def result := x.answer (x.base.position.offset x.t.cap).toUInt64 x.base.index
def work := x.count+x.base.work
def spec : Call :=
  ⟨x.args none,x.r.mem,x.r.policy,x.work,x.result.ok,x.result.out,x.r.mem⟩
theorem keySize (h : i∈x.chain.nodes) : (x.t.get i).sized :=
  x.sized _ ((WordSet.resident _).mpr ⟨i,x.base.valid.stored h⟩)
theorem price : x.r.group≤x.count := x.r.complete_words
end Request

structure Cursor where
  req : Request
  scan : SetProbe.Cursor keys
  origin : scan.r=req.chain

namespace Cursor
variable (x : Cursor)
def answer := x.req.answer x.scan.position x.scan.index
def advance (h : x.scan.xs≠[]) (s : Slots) : Cursor := ⟨x.req,x.scan.next h s,x.origin⟩
def save (s : Slots) : Cursor := ⟨x.req,SetProbe.newSave x.scan s,x.origin⟩
def begin_ (r : Request) : Cursor := ⟨r,SetProbe.begin_ r.chain,rfl⟩

theorem start (r : Request) : (begin_ r).answer=r.result := by
  have cut := WordSet.Find.cut r.base
  have i : (SetProbe.begin_ r.chain).index=r.base.index := congrArg WordSet.found cut
  have addr : (SetProbe.begin_ r.chain).position=(r.base.position.offset r.t.cap).toUInt64 := by
    change ((WordSet.pred (WordSet.home r.base.t.cap r.base.query)
      (WordSet.Find.probe r.base).cut.before).offset r.base.t.cap).toUInt64=_
    rw [cut,WordSet.home,WordSet.Find.route];rfl
  unfold answer begin_;dsimp only;rw [i,addr];rfl

theorem miss (e : x.scan.xs=[]) : x.answer=⟨false,x.req.args none,x.req.r.mem⟩ := by
  have stop : x.scan.index=none := by simp [SetProbe.Cursor.index,SetProbe.Cursor.target,e];rfl
  unfold answer;rw [stop];rfl

theorem hit (h : x.scan.xs≠[]) (yes : x.scan.r.accept x.scan.fst) :
    x.answer=⟨true,x.req.args (word x.scan.at_) (word x.scan.fst.toUInt64)
      (some (ContentKey.view x.scan.item)),x.req.r.mem⟩ := by
  obtain ⟨where_,i⟩ := SetProbe.Cursor.exact h yes
  unfold answer SetProbe.Cursor.position
  rw [where_,i,SetProbe.Cursor.item,SetProbe.Cursor.at_,x.origin];rfl

theorem shift (h : x.scan.xs≠[]) (no : x.scan.r.accept x.scan.fst=false) (s : Slots) :
    (x.advance h s).answer=x.answer := by
  simp only [answer,advance,SetProbe.Cursor.position,SetProbe.Cursor.goal,SetProbe.Cursor.index,SetProbe.Cursor.shift h no s]
  rfl
end Cursor
end Vive.Core.Reference.Library.PackedKey.Set
