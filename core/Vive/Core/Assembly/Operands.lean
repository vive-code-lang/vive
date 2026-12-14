-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! GNU named operands use %[name] or a single-letter register
    modifier such as %w[name]. A doubled percent sign is literal. -/
namespace Vive.Core.Assembly

/-- Copy each complete name once. Its start and the current cursor
    are byte offsets in the original instruction. -/
def scanOperands (s : String) (i : String.Pos) (key : Option String.Pos)
    (found : List String) : Option (List String) :=
  if live : i.byteIdx < s.utf8ByteSize then
    have ok : ¬s.atEnd i := by simpa [String.atEnd] using live
    let next := s.next' i ok
    let c := s.get' i ok
    if let some start := key then
      if c == ']' then scanOperands s next none (s.extract start i :: found)
      else scanOperands s next key found
    else if c == '%' && next.byteIdx < s.utf8ByteSize then
      let after := s.next next
      let t := s.get next
      if t == '%' then scanOperands s after none found
      else if t == '[' then scanOperands s after (some after) found
      else if t.isAlpha && s.get after == '[' then
        let first := s.next after
        scanOperands s first (some first) found
      else scanOperands s next none found
    else scanOperands s next none found
  else if key.isSome then none else some found.reverse
termination_by s.utf8ByteSize - i.byteIdx
decreasing_by
  all_goals
    apply Nat.sub_lt_sub_left live
    repeat first | exact s.lt_next _ | apply Nat.lt_trans (s.lt_next _)

def operands? (s : String) : Option (List String) := scanOperands s 0 none []

end Vive.Core.Assembly
