import Std.Tactic.BVDecide

private def pair (lead tail : BitVec 8) : Bool :=
  (0xc2#8).ule lead && lead.ule 0xdf#8 && (0x80#8).ule tail && tail.ule 0xbf#8

private def fourPairs (word : BitVec 64) : Bool :=
  ((word &&& 0xe0c0e0c0e0c0e0c0#64) == 0xc080c080c080c080#64) &&
  ((((word &&& 0x1e001e001e001e00#64) - 0x0100010001000100#64) &&& 0x8000800080008000#64) == 0#64)

/-- The eight-byte shortcut admits exactly four well-formed two-byte scalars. -/
theorem packed_utf8_four_pairs (a b c d e f g h : BitVec 8) :
    fourPairs (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h) =
      (pair a b && pair c d && pair e f && pair g h) := by
  unfold fourPairs pair
  bv_decide
