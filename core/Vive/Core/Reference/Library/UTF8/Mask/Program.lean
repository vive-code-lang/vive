-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Mask.Complete
import Vive.Core.Reference.Library.Adapter.Formula.Reader

/-! A decision diagram for the selected packed classifier. Its
    two-byte shortcut and nibble test decide the proved mask predicate. -/
namespace Vive.Core.Reference.Library.UTF8.Mask

open Adapter
abbrev Term := Formula Unit
abbrev Branch := Formula.Tree Unit Bool
private def data : Term := .var ()
private def test (x y : Term) (a b : Branch) := Diagram.branch (Formula.Test.mk .eq x y) a b
private def accepted : Branch := .leaf true
private def denied : Branch := .leaf false

def program : Branch :=
  let x := data
  let low := Formula.lit Bytes.Lanes.low
  let high := x &&& Formula.lit Bytes.Lanes.high
  let lead := high &&& (x <<< 1)
  let bit5 := x <<< 2
  let bit4 := x <<< 3
  let wide := lead &&& bit5
  let longest := wide &&& bit4
  let bits := x &&& low
  let legal := (bits + Formula.lit (Bytes.Lanes.fill 62)) ^^^ (bits + Formula.lit (Bytes.Lanes.fill 11))
  let cont := high ^^^ lead
  let required := ((lead >>> 8) ||| (wide >>> 16)) ||| (longest >>> 24)
  let tail := ((lead &&& 128) ||| (wide &&& 0x8080)) ||| (longest &&& 0x808080)
  let upper := wide &&& ((bit5 <<< 8) ||| ((bit4 <<< 8) &&& longest))
  let third := upper &&& (longest ^^^ Formula.lit Endian.maxWord)
  let excluded := ((upper >>> 5) ||| (third >>> 4)) ||| (third >>> 7)
  let diff := (x &&& Formula.lit (Bytes.Lanes.fill 15)) ^^^ excluded
  let narrow := test (lead &&& 128) 0 (test (lead >>> 8) cont accepted denied) denied
  let second := test ((diff + low) &&& wide) wide accepted denied
  let full := test required cont (test tail 0 second denied) denied
  test high 0 accepted (test (legal &&& lead) lead (test wide 0 narrow full) denied)

theorem agrees (w : UInt64) : program.eval (Formula.Test.run (fun _ => w)) = decide (accepts w) := by
  change (if highs w == 0 then true else
    if allowed w == two w then
      if three w == 0 then
        if two w &&& 128 == 0 then (if two w >>> 8 == actual w then true else false) else false
      else
        if need w == actual w then
          if overhang w == 0 then (if eligible w == three w then true else false) else false
        else false
    else false) = _
  apply Bool.eq_iff_iff.mpr
  by_cases h : three w = 0
  · simp [accepts,h,need,overhang,four,and_comm]
  · simp [accepts,h]

structure Input where
  w : UInt64
  mem : Memory
  policy : RunPolicy

def values (x : Input) : Env Unit Unit where
  scalar _ := x.w
  object _ := .word 0
  policy := x.policy
  memory _ := x.mem

def args (x : Input) := #[word x.w]
def spec (x : Input) : Call := ⟨args x,x.mem,x.policy,0,decide (accepts x.w),args x,x.mem⟩
private def slots : Template Term Unit := #[.word (.ref data)]
private def paths (p : Checked) : Cases spec program.Leaf Term Unit p where
  all := program.leaves.attach
  covers := List.mem_attach _
  classify := Formula.choose program values
  world := Formula.world values program
  pattern b := ⟨slots,b.out,slots,0⟩
  meaning b x := by
    have e : b.out = decide (accepts x.val.w) := (Formula.chosen x).trans (agrees _)
    simp only [e]; rfl
  reader := Formula.reader p values program

abbrev Worker (p : Checked) (proc : CheckedProc) := Implementation spec p proc
def raw? (p : Checked) (proc : CheckedProc) : Option (Worker p proc) := (paths p).certify? proc

end Vive.Core.Reference.Library.UTF8.Mask
