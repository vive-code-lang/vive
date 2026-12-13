-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Model

/-! Functional contracts for shared windows and loans of elements.
    Valid endpoints are relative to the current descriptor, including
    when that descriptor starts inside the backing array. -/
namespace Vive.Core.Reference.Library.Collection

namespace Sequence
def view : Source := ⟨.slice,"data"⟩
def buffer : Source := ⟨.buffer,"data"⟩
def root (s : Source) := if s.kind=.slice then store s else (store s).ref
def low := arg "first"
def high := arg "end"
def mid := arg "mid"
def pos := arg "index"
def loan (s : Source) (p : Scalar) := (element s p).ref
def openAt (s : Source) (first n : Scalar) (hit : Tree (Option (List Term))) :=
  Adapter.Diagram.branch (Question.range s first n) hit no

def sub (s : Source) : Contract :=
  let n := high-low
  readOnly [root s,bits low,bits high] 1 <|
    .branch (.cmp .le low high) (openAt s low n (yes [part s low n])) no
def initialized (s : Source) (source : Term) : Contract :=
  readOnly [source] 1 (yes [.atom (.whole s)])
def entire (s : Source) (source : Term) : Contract :=
  let n := length s
  readOnly [source] 1 (openAt s 0 n (yes [part s 0 n]))
def get (s : Source) (args : List Term) (i : Scalar) : Contract :=
  readOnly args 1 (.branch (.has s i) (yes [loan s i]) no)
def atIndex (s : Source) := get s [root s,bits pos] pos
def first (s : Source) := get s [root s] 0
def last (s : Source) := get s [root s] (length s-1)
def isEmpty (args : List Term) (len : Scalar) : Contract :=
  readOnly args 1 (.branch (.cmp .eq len 0) (yes [bits 1]) (yes [bits 0]))
def count (args : List Term) (n : Scalar) : Contract := readOnly args 1 (yes [bits n])
def splitAt (s : Source) : Contract :=
  let n := length s-mid
  readOnly [root s,bits mid] 2 <| .branch (.cmp .le mid (length s))
    (openAt s 0 mid (openAt s mid n (yes [part s 0 mid,part s mid n]))) no
def splitFirst (s : Source) : Contract :=
  let n := length s-1
  readOnly [root s] 2 <| .branch (.has s 0)
    (openAt s 1 n (yes [loan s 0,part s 1 n])) no
def splitLast (s : Source) : Contract :=
  let n := length s-1
  readOnly [root s] 2 <| .branch (.cmp .eq (length s) 0) no <|
    .branch (.has s n) (openAt s 0 n (yes [loan s n,part s 0 n])) no

end Sequence

end Vive.Core.Reference.Library.Collection
