-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Joining.Measure.Reader
import Vive.Core.Reference.Library.Collection.Joining.Frame
import Vive.Core.Reference.Library.Collection.Cloning.Repeat.Reader

/-! The direct join calls the selected length worker and delegates
    separator-only output to the slice repetition worker. -/
namespace Vive.Core.Reference.Library.Collection.Joining.Copy

def code (measure repeat_ : String) : List Instr := [
  .step (.len 3 1) 1 1,.step (.call measure [] [0,3,4] []) 2 24,
  .step (.len 5 0) 3 3,.step (.cmp .eq (.reg 5) (.lit 0)) 10 4,
  .step (.bin .sub 6 (.reg 5) (.lit 1)) 5 5,.step (.bin .mul 7 (.reg 6) (.reg 3)) 6 6,
  .step (.cmp .eq (.reg 4) (.reg 7)) 7 10,.step (.call repeat_ [] [1,6,8] []) 8 24,
  .step (.move 8 2) 9 9,.ret true,.step (.init 2 (.reg 4)) 11 24,
  .step (.set 9 (.lit 0)) 12 12,.step (.cmp .lt (.reg 9) (.reg 5)) 13 22,
  .step (.cmp .eq (.reg 9) (.lit 0)) 15 14,.step (.appendSlice 2 1) 15 23,
  .step (.borrowCell 10 0 (.reg 9)) 16 23,.step (.object (.reborrow 11 10)) 17 17,
  .step (.appendSlice 2 11) 18 25,.step (.bin .add 9 (.reg 9) (.lit 1)) 19 19,
  .step (.drop 11) 20 20,.step (.drop 10) 21 21,.jump 12,.ret true,
  .step (.drop 2) 24 24,.ret false,
  .step (.drop 11) 26 26,.step (.drop 10) 27 27,.jump 23]

structure Reader (p : Checked) (q : CheckedProc) where
  measure : Measure.Worker p
  copy_ : Library.Worker p (fun q=>PLift (Cloning.Repeat.Shape q))
  body : Body q (code measure.name copy_.name) 9

end Vive.Core.Reference.Library.Collection.Joining.Copy
