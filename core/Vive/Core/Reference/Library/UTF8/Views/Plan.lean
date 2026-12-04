-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Octets.Resident
import Vive.Core.Reference.Library.Collection.Sequence
import Vive.Core.Reference.Library.Collection.Octet

/-! Checked UTF-8 views carry relative endpoints while their
    bytes stay in a host descriptor or an owned byte vector. -/
namespace Vive.Core.Reference.Library.UTF8

namespace Views

open Collection
open Collection (Scalar)
inductive Form where | borrowed | vector | string deriving DecidableEq

namespace Plan
abbrev Reply := Tree (Option (List Term))
def raw : Source := ⟨.bytes,"data"⟩
def bytes : Source := ⟨.octetBuffer,"data"⟩
def root : Form → Source | .borrowed => raw | _ => bytes
def capacity := bits (arg "capacity")
def vector := tuple [store bytes,capacity]
def string := tuple [vector]
def holder : Form → Term | .borrowed => store raw | .vector => vector.ref | .string => string.ref
def length_ (f : Form) := Collection.length (root f)
def left := arg "start"
def right := arg "stop"
def width := right-left
def low := arg "low"
def high := arg "high"
def pos := arg "index"
def absolute (s : Scalar) := left+s
def token (a b : Scalar) := tuple [bits a,bits b]
def view := token left right
def args (f : Form) := [holder f,view]
def word (i : Scalar) := yes [bits i]
def has : Form → Scalar → Question | .borrowed,i => .fits raw i 1 | _,i => .has bytes i
def fetch : Form → Scalar → Scalar
  | .borrowed,i => compute (.byte raw .u8) i 0
  | _,i => Collection.Octet.wide (Collection.Octets.resident bytes i)
def load (f : Form) (i : Scalar) (ok : Scalar → Reply) : Reply :=
  .branch (has f i) (ok (fetch f i)) no
def lead (f : Form) (i : Scalar) (ok bad : Reply) : Reply :=
  load f i fun b => .branch (.cmp .eq (.bin .band b 192) 128) bad ok
def boundary (f : Form) (i : Scalar) (ok bad : Reply) : Reply :=
  let check := lead f i ok bad
  if f=.borrowed then
    .branch (.cmp .eq i left) ok (.branch (.cmp .eq i right) ok check)
  else .branch (.cmp .le (length_ f) i) (.branch (.cmp .eq i (length_ f)) ok bad) check

def asView := readOnly [holder .string] 1 (yes [token 0 (length_ .string)])
def count (f : Form) := Sequence.count (args f) width
def empty (f : Form) := Sequence.isEmpty (args f) width
def read (f : Form) := readOnly [holder f,bits pos] 1 (load f pos word)
def readView (f : Form) := readOnly (args f++[bits pos]) 1 <|
  .branch (.cmp .lt pos width) (load f (absolute pos) word) no
def check (f : Form) := readOnly [holder f,bits pos] 1 (boundary f pos (word 1) (word 0))
def checkView (f : Form) :=
  let ok := word 1
  let bad := word 0
  let test := boundary f (absolute pos) ok bad
  readOnly (args f++[bits pos]) 1 (if f=.borrowed then .branch (.cmp .le pos width) test bad
    else .branch (.cmp .le width pos) (.branch (.cmp .eq pos width) ok bad) test)
def split (f : Form) :=
  let mid := absolute pos
  readOnly (args f++[bits pos]) 2 <|
    .branch (.cmp .le pos width) (boundary f mid (yes [token left mid,token mid right]) no) no
def rightOK (f : Form) (ok : Reply) :=
  let test := boundary f (absolute high) ok no
  if f=.borrowed then test else .branch (.cmp .eq high width) ok (.branch (.cmp .eq high low) ok test)
def both (f : Form) (ok : Reply) :=
  let after := rightOK f ok
  let test := boundary f (absolute low) after no
  if f=.borrowed then test else .branch (.cmp .eq low 0) after (.branch (.cmp .eq low width) ok test)
def sub (f : Form) := readOnly (args f++[bits low,bits high]) 1 <|
  .branch (.cmp .le low high) (.branch (.cmp .le high width) (both f (yes [token (absolute low) (absolute high)])) no) no

def window (a n : Scalar) := Sequence.openAt bytes a n (yes [part bytes a n])
def slice (f : Form) := readOnly [holder f,bits left,bits (arg "count")] 1 (window left (arg "count"))
def data := readOnly [holder .string] 1 (window 0 (length_ .string))
def viewData := readOnly (args .string) 1 (window left width)
def unbox : Contract := ⟨[string,none],success [none,vector]⟩
def iter (out : Term) := readOnly (args .string) 1 (yes [out])
def bytesNext (back : Bool) : Contract :=
  let state := fun t o => [some (holder .string),some t,o]
  let input := state view none
  let i := if back then right-1 else left
  let next := if back then token left i else token (left+1) right
  ⟨input,.branch (.cmp .lt left right)
    (.branch (has .string i) (success (state next (bits (fetch .string i)))) (refuse input)) (refuse input)⟩
end Plan
end Views

end Vive.Core.Reference.Library.UTF8
