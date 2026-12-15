-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WriteRange
import Vive.Core.Reference.Library.ByteCopy.Write.Model
import Vive.Core.Reference.Library.ByteCopy.Transfer.Reader
import Vive.Core.Reference.Library.ByteCopy.Append.Reader

/-! A write crosses the initialized end only after the capacity
    preflight. In place, the copy receives a narrowed byte loan. -/
namespace Vive.Core.Reference.Library.ByteCopy.Write
open Machine

def window : CallWindow := ⟨1,.reg 1,.reg 7,1⟩
def code (prepare append copy : String) : List Instr :=
  WriteRange.code 13
    [.step (.call prepare [] [0,1,3] []) 7 13,.step (.call append [] [0,2] []) 8 13,.jump 12,
     .step (.len 7 2) 10 10,.step (.lend 9 0 (.buffer (.scalar .octet)) .octet) 11 11,
     .step (.call copy [] [2,9,8] [window]) 15 17,.ret true,.ret false,
     .step (.endLoans [9]) 12 12,.step (.restore 0 9 (.buffer (.scalar .octet)) .octet true) 14 14,
     .step (.endLoans [9]) 13 13,.step (.restore 0 9 (.buffer (.scalar .octet)) .octet true) 16 16]

structure Writes (p : Checked) (q : CheckedProc) where
  prepare : Worker p (Collection.Dense.Batch.Prepare.Prepares p)
  append : Worker p (fun q => PLift (Append.Shape q true))
  copy : Worker p (Transfer.Copies p)
  body : Body q (code prepare.name append.name copy.name) 7

def Request.range (r : Request) : WriteRange :=
  ⟨r.cap,r.live,r.first,.byteView r.view,r.width,r.size,rfl,r.extent,r.sized,Nat.lt_of_le_of_lt r.valid r.fit⟩

def work (r : Request) (xs : Array Value) (width count loan : Option Value := none) :=
  r.range.bodySlots xs [width,count,loan]

end Vive.Core.Reference.Library.ByteCopy.Write
