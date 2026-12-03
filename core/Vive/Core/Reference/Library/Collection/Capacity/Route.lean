-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Construction
import Vive.Core.Reference.Library.Collection.Handle

/-! A capacity change first chooses a logical destination. Byte
    containers then round that destination to their backing alignment. -/
namespace Vive.Core.Reference.Library.Collection

namespace Capacity
inductive Style where | vector | heap | bytes | text
  deriving DecidableEq
def Style.packed : Style → Bool | .bytes | .text => true | _ => false
def Style.store (record : List α → α) (d n : α) : Style → α
  | .vector => d
  | .heap => record [d]
  | .bytes => record [d,n]
  | .text => record [record [d,n]]
inductive Mode where | reserve (exact_ : Bool) | shrink (fit : Bool) | box
  deriving DecidableEq
def Mode.arg? : Mode → Option String
  | .reserve _ => some "additional" | .shrink false => some "minimum" | _ => none
def Mode.arg (m : Mode) := (m.arg?.map Collection.arg).getD 0
def Mode.grow : Mode → Bool | .reserve _ => true | _ => false
def Mode.frame (m : Mode) (record : List α → α) (val a : α) (success : Bool) : List (Option α) :=
  match m with
  | .box => if success then [none,some (record [val])] else [some val,none]
  | .shrink true => [some val]
  | _ => [some val,some a]

abbrev cells := Sequence.buffer
def old (s : Style) := if s.packed then arg "capacity" else capacity cells
def count := length cells
def needed (n : Scalar) := count+n
def params (s : Style) (m : Mode) (d : Term) (n : Scalar) (ok : Bool) :=
  m.frame tuple (s.store tuple d (bits n)) (bits m.arg) ok
def args (s : Style) (m : Mode) := params s m (store cells) (old s) false
inductive Route (α) where | invalid | keep | ask (target : α)
namespace Choose
abbrev RouteTree := Tree (Route Scalar)
def invalid : RouteTree := .leaf .invalid
def keep : RouteTree := .leaf .keep
def ask (n : Scalar) : RouteTree := .leaf (.ask n)
def bigger (a b : Scalar) (k : Scalar → RouteTree) := Adapter.Diagram.branch (Question.cmp .lt a b) (k b) (k a)
def geometric (n cap : Scalar) : RouteTree := .branch (.cmp .eq cap 0)
  (bigger 4 n ask)
  (.branch (.cmp .le cap (cap+cap)) (bigger (cap+cap) n ask) (ask n))
def vector (a cap : Scalar) (exact_ : Bool) : RouteTree :=
  let n := needed a
  .branch (.cmp .le count n)
    (if exact_ then ask n else .branch (.cmp .lt cap n) (geometric n cap) keep) invalid

def checked (n : Scalar) : RouteTree :=
  if n = 0 then ask 0 else .branch (.cmp .lt Construction.limit n) invalid
    (.branch (.cmp .le n (Construction.Text.padded n)) (ask n) invalid)
def bytes (a cap : Scalar) (exact_ : Bool) : RouteTree :=
  let n := needed a
  let candidate := if exact_ then checked n else bigger (cap+cap) n (fun v =>
    .branch (.cmp .lt v 8) (ask 8) (checked v))
  .branch (.cmp .lt (cap-count) a)
    (.branch (.cmp .le a (Construction.limit-count)) candidate invalid) keep
def shrink (s : Style) (cap n : Scalar) : RouteTree :=
  let lower := bigger count n (fun v => .branch (.cmp .lt v cap) (checked v) keep)
  if s=.text then .branch (.cmp .lt n cap) (.branch (.cmp .lt count cap) (bigger count n checked) keep) keep else lower
def route (s : Style) (m : Mode) : RouteTree :=
  let cap := old s
  match m with
  | .reserve exact_ => if s.packed then bytes m.arg cap exact_ else vector m.arg cap exact_
  | _ => if s.packed then shrink s cap m.arg else ask m.arg
end Choose
def demand (s : Style) (m : Mode) (n : Scalar) :=
  let cap := if s.packed then Construction.Text.align n else n
  if m.grow then Demand.grow cells cap else Demand.shrink cells cap
def stage (s : Style) (m : Mode) : Route Scalar → Tree Outcome
  | .invalid => refuse (args s m)
  | .keep => success (args s m)
  | .ask n =>
    let d := demand s m n
    let out := params s m (Issue.mark [] d) n true
    .branch (.admit [] d) (success out [.request d true]) (.leaf ⟨false,args s m,[.request d false]⟩)
def resize (s : Style) (m : Mode) : Contract := ⟨args s m,(Choose.route s m).bind (stage s m)⟩
def boxedView : Contract :=
  let n := count-0
  readOnly [(tuple [store cells]).ref] 1 (.branch (.cmp .le 0 count) (Sequence.openAt cells 0 n (yes [part cells 0 n])) no)
end Capacity

end Vive.Core.Reference.Library.Collection
