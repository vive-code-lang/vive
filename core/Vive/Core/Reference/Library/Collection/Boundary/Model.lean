-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Boundary.Contract

/-! The distance of a probe counts residents from the chosen end of
    the remaining slice. Inclusive forward scans ask about the last
    resident, while backward scans already include it in the result. -/
namespace Vive.Core.Reference.Library.Collection

namespace Boundary

abbrev Group := List Value
structure Slice where
  data : Subarray Value
  fits : data.size < 2^64
  policy : RunPolicy := {}
  mem : Memory := {}
structure Window where
  source : Slice
  low : Nat
  high : Nat
structure Point where
  size : Nat
  hit : Bool := false
  deriving DecidableEq

def word (n : Nat) := Value.word n.toUInt64
def flag (b : Bool) : Nat := if b then 1 else 0
def limit (m : Mode) (back : Bool) : Nat := if m=.inclusive && !back then 1 else 0
def first (m : Mode) (back : Bool) : Point := ⟨1-limit m back,false⟩
def target (m : Mode) (back : Bool) (p : Point) := p.size+limit m back
def stopped : Mode → UInt64 → Bool
  | .adjacent,x => decide (x = 0)
  | .inclusive,x => decide (x ≠ 0)
def answer (m : Mode) (back : Bool) (p : Point) (x : UInt64) : Point :=
  if stopped m x then ⟨target m back p,true⟩ else ⟨p.size+1,false⟩
def Window.valid (w : Window) := w.low≤w.high ∧ w.high≤w.source.data.size
def Window.length (w : Window) := w.high-w.low
def Window.at_ (w : Window) (back : Bool) (n : Nat) := if back then w.high-n else w.low+n
def Window.point (w : Window) (m : Mode) (back : Bool) (p : Point) :=
  0<w.length ∧ p.size≤w.length ∧ 1≤target m back p ∧ (p.hit → 0<p.size)
def Window.pending (w : Window) (p : Point) := !p.hit && p.size<w.length
def Window.tail (w : Window) (back : Bool) (n : Nat) :=
  if back then {w with high:=w.high-n} else {w with low:=w.low+n}
def Window.piece (w : Window) (back : Bool) (n : Nat) :=
  if back then {w with low:=w.high-n} else {w with high:=w.low+n}
def Window.token (w : Window) := Value.record [word w.low,word w.high]
def Window.state (w : Window) (back : Bool) (p : Point) :=
  [word w.low,word w.high,word (w.at_ back p.size),word (flag back)]
def Window.probe (w : Window) (back : Bool) (p : Point) := Value.record (w.state back p)
def Window.scan (w : Window) (back : Bool) (p : Point) := Value.record (w.state back p ++ [word (flag p.hit)])
def Window.descriptor (w : Window) :=
  let v := w.source.data
  Value.slice v.array (v.start+w.low) (v.start+w.high)
def Slice.element (s : Slice) (n : Nat) := (s.data[n]?).getD default
def Slice.observations (s : Slice) (m : Mode) (i : Nat) : Group :=
  match m with
  | .adjacent => [s.element (i-1),s.element i]
  | .inclusive => [s.element (i-1)]
def Window.observe (w : Window) (m : Mode) (back : Bool) (p : Point) :=
  w.source.observations m (w.at_ back (target m back p))
def Slice.all (s : Slice) : Window := ⟨s,0,s.data.size⟩
def Slice.call (s : Slice) (args : List (Option Value)) (out : Option (List (Option Value))) : Adapter.Call :=
  let slots := fun xs => (some (Store.slice s.data) :: xs).toArray
  ⟨slots args,s.mem,s.policy,0,out.isSome,slots (out.getD args),s.mem⟩
def open_ (s : Slice) := s.call [none] (some [some s.all.token])
def hint (w : Window) := w.source.call [w.token,none,none]
  (some [w.token,word (if w.length=0 then 0 else 1),word w.length])
def begin_ (w : Window) (m : Mode) (back : Bool) := w.source.call [w.token,none]
  (if w.length=0 then none else some [none,w.scan back (first m back)])
def ask (w : Window) (m : Mode) (back : Bool) (p : Point) :=
  w.source.call ([some (w.scan back p),none] ++ List.replicate (Plan.probeWidth m) none) <|
    if w.pending p then some (none :: some (w.probe back p) :: (w.observe m back p).map (some ∘ Value.reference)) else none
def respond (w : Window) (m : Mode) (back : Bool) (p : Point) (x : UInt64) :=
  w.source.call [w.probe back p,Value.word x,none] (some [none,Value.word x,w.scan back (answer m back p x)])
def finish (w : Window) (back : Bool) (p : Point) := w.source.call [w.scan back p,none,none]
  (if w.pending p then none else some [none,(w.tail back p.size).token,(w.piece back p.size).descriptor])
end Boundary

end Vive.Core.Reference.Library.Collection
