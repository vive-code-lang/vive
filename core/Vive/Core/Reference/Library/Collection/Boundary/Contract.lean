-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Sequence

/-! Shared partitions formed by an adjacent-pair decision or an
    inclusive separator. A scan may publish its cut at exhaustion
    or after a caller decision stops the search. -/
namespace Vive.Core.Reference.Library.Collection

namespace Boundary

open Sequence (view loan)
inductive Mode where | adjacent | inclusive deriving DecidableEq, Repr

namespace Plan
def vals (ns : List Scalar) := tuple (ns.map bits)
def left := arg "left"
def right := arg "right"
def cut := arg "cut"
def rev := arg "reverse"
def stopped := arg "stopped"
def choice := arg "choice"
def source := store view
def iter := vals [left,right]
def scan (i d e : Scalar) := vals [left,right,i,d,e]
def current := scan cut rev stopped
def awaiting := vals [left,right,cut,rev]
def direction (f : Bool → Tree Outcome) := Adapter.Diagram.branch (.cmp .eq rev 0) (f false) (f true)

def open_ := readOnly [source] 1 (yes [vals [0,length view]])
def hint := readOnly [source,iter] 2 <|
  let size := right-left
  .branch (.cmp .eq size 0) (yes [bits 0,bits size]) (yes [bits 1,bits size])
def begin_ (mode : Mode) (back : Bool) : Contract :=
  let at_ := if back then right-1 else if mode=.inclusive then left else left+1
  let args := [some source,some iter,none]
  ⟨args,.branch (.cmp .eq left right) (refuse args)
    (success [some source,none,some (scan at_ (if back then 1 else 0) 0)])⟩
def probeWidth : Mode → Nat | .adjacent => 2 | .inclusive => 1
def probing (mode : Mode) := [some source,some current,none] ++ List.replicate (probeWidth mode) none
def probes (ts : List Scalar) := success ([some source,none,some awaiting] ++ fill (ts.map (loan view)))
def edge (back : Bool) := if back then left else right
def readyProbe (mode : Mode) : Tree Outcome :=
  let miss := refuse (probing mode)
  match mode with
    | .adjacent =>
      .branch (.cmp .lt left cut)
        (.branch (.cmp .lt cut right)
          (.branch (.has view (cut-1)) (.branch (.has view cut) (probes [cut-1,cut]) miss) miss) miss) miss
    | .inclusive => direction fun back =>
      let item := if back then cut-1 else cut
      .branch (.cmp .eq cut (edge back)) miss (.branch (.has view item) (probes [item]) miss)
def ask_ (mode : Mode) : Contract :=
  let args := probing mode
  ⟨args,.branch (.cmp .eq stopped 0) (readyProbe mode) (refuse args)⟩

def decided (i : Scalar) (hit : Bool) := success
  [some source,none,some (bits choice),some (scan i rev (if hit then 1 else 0))]
def response (mode : Mode) : Contract :=
  let pass := direction fun back => decided (if back then cut-1 else cut+1) false
  let result := match mode with
    | .adjacent => Adapter.Diagram.branch (.cmp .eq choice 0) (decided cut true) pass
    | .inclusive => .branch (.cmp .eq choice 0) pass (direction (fun back => decided (if back then cut else cut+1) true))
  ⟨[some source,some awaiting,some (bits choice),none],result⟩
def finishArgs := [some source,some current,none,none]
def start (back : Bool) := if back then cut else left
def count (back : Bool) := (if back then right else cut)-start back
def rest (back : Bool) := if back then vals [left,cut] else vals [cut,right]
def published (back : Bool) := success [some source,none,some (rest back),some (part view (start back) (count back))]
def publish (back : Bool) := Adapter.Diagram.branch (.range view (start back) (count back))
  (published back) (refuse finishArgs)
def finish_ (mode : Mode) : Contract :=
  let args := finishArgs
  let miss := refuse args
  let ready := direction publish
  let pending := direction fun back => .branch (.cmp .eq cut (edge back)) (publish back) miss
  let result := match mode with
    | .adjacent => Adapter.Diagram.branch (.cmp .eq stopped 1) ready pending
    | .inclusive => .branch (.cmp .eq stopped 0) pending ready
  ⟨args,result⟩
end Plan
end Boundary

end Vive.Core.Reference.Library.Collection
