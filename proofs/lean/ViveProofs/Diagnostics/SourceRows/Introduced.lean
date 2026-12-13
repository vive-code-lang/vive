-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.SourceRows.Origin

/-! The commands introduced by operand preparation and native call elaboration. -/
namespace ViveProofs.Diagnostics.SourceRows
open Vive.Core

def introduced := ["ref.local","borrow.place","read.place","set","lend octets","lend elements","span.open","slice.open","view.open","drop","call","jump"]

def Accepts (holds : Line → Prop) (loc : String) :=
  ∀ line, line.location = loc → line.words.headD "" ∈ introduced → holds line

private theorem generated {line : Line} (here : line.location = loc) (op : line.words.headD "" ∈ introduced) :
    Generated loc line :=
  ⟨here,fun h => by simp [h,introduced] at op⟩

theorem Source.accepts (h : Source d parent) : Accepts (Source d) parent.location :=
  fun _ here op => h.new (generated here op)

theorem header (d : Proc) : Accepts (Source d) d.location := fun _ here op => .header (generated here op)

end ViveProofs.Diagnostics.SourceRows
