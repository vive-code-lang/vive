-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Mask.Complete
import Vive.Core.Reference.Library.Adapter.Formula.Reader

/-! A decision diagram for the selected packed classifier. Its
    arithmetic includes the two nested octet-comparison helpers.
    The recorded branch outcomes imply the proved mask predicate. -/
namespace Vive.Core.Reference.Library.UTF8.Mask

open Adapter
abbrev Term := Formula Unit
abbrev Branch := Formula.Tree Unit Bool
private def data : Term := .var ()
private def greater (x : Term) (b : UInt8) :=
  let y := Formula.lit (Bytes.Lanes.fill b)
  let cmp := (x ||| Formula.lit Bytes.Lanes.high)-(y &&& Formula.lit Bytes.Lanes.low)
  let diff := x ^^^ y
  ((cmp &&& (diff ^^^ Formula.lit Endian.maxWord)) ||| (x &&& diff)) &&& Formula.lit Bytes.Lanes.high
private def special (x : Term) (b : UInt8) :=
  let bits := x ^^^ Formula.lit (Bytes.Lanes.fill b)
  let low := Formula.lit Bytes.Lanes.low
  (((((bits &&& low)+low) ||| bits) ||| low) ^^^ Formula.lit Endian.maxWord) >>> 8
private def test (x y : Term) (a b : Branch) := Diagram.branch (Formula.Test.mk .eq x y) a b
private def accepted : Branch := .leaf true
private def denied : Branch := .leaf false

def program : Branch :=
  let x := data
  let high := x &&& Formula.lit Bytes.Lanes.high
  let lead := high &&& (x <<< 1)
  let wide := lead &&& (x <<< 2)
  let longest := wide &&& (x <<< 3)
  let required := ((lead >>> 8) ||| (wide >>> 16)) ||| (longest >>> 24)
  let tail := ((lead &&& 128) ||| (wide &&& 0x8080)) ||| (longest &&& 0x808080)
  let a := x <<< 2
  let b := (x <<< 3) ||| a
  let e0 := special x 224
  let ed := special x 237
  let f0 := special x 240
  let f4 := special x 244
  let bad := ((((e0 &&& a) ^^^ e0) ||| (ed &&& a)) ||| ((f0 &&& b) ^^^ f0)) ||| (f4 &&& b)
  let exceptional := test (greater x 245) 0 (test bad 0 accepted denied) denied
  let valid := test (greater x 194 &&& lead) lead (test wide 0 accepted exceptional) denied
  test high 0 accepted (test required (high ^^^ lead) (test tail 0 valid denied) denied)

theorem agrees (w : UInt64) : program.eval (Formula.Test.run (fun _ => w)) = decide (accepts w) := by
  change (if highs w == 0 then true else
    if need w == actual w then
      if overhang w == 0 then
        if allowed w == two w then
          if three w == 0 then true else
            if exceptional w == 0 then (if bad w == 0 then true else false) else false
        else false
      else false
    else false) = _
  apply Bool.eq_iff_iff.mpr; simp [accepts]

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
