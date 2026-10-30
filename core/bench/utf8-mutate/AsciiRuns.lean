import Std.Tactic.BVDecide

namespace Vive.Std.Utf8

private def equalLanes (value repeated : BitVec 64) : BitVec 64 :=
  let lo : BitVec 64 := 0x7f7f7f7f7f7f7f7f
  let bits := value ^^^ repeated
  ~~~(((bits &&& lo) + lo) ||| bits ||| lo)

private def spaceLanes (word : BitVec 64) : BitVec 64 :=
  let hi : BitVec 64 := 0x8080808080808080
  let marked := word ||| hi
  let lower := marked - 0x0909090909090909
  let upper := marked - 0x0e0e0e0e0e0e0e0e
  let controls := lower &&& (~~~upper) &&& (~~~word) &&& hi
  (controls ^^^ equalLanes word 0x0b0b0b0b0b0b0b0b) ||| equalLanes word 0x2020202020202020

private def spaceBit (c : BitVec 8) : BitVec 8 :=
  if c == 9 || c == 10 || c == 12 || c == 13 || c == 32 then 128 else 0

theorem ascii_space_lanes (a b c d e f g h : BitVec 8) :
    spaceLanes (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h) =
      spaceBit a ++ spaceBit b ++ spaceBit c ++ spaceBit d ++
      spaceBit e ++ spaceBit f ++ spaceBit g ++ spaceBit h := by
  unfold spaceLanes equalLanes spaceBit
  bv_decide

#print axioms ascii_space_lanes
end Vive.Std.Utf8
