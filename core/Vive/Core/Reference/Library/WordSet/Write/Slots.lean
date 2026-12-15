-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Write.Branch
import Vive.Core.Reference.Library.WordSet.Read.Reader

/-! The frame distinguishes the offered and resident keys. During storage growth, row and directory marks name
    both the original and the proposed owner. -/
namespace Vive.Core.Reference.Library.WordSet.Write
variable {K : Type} [Key K] [QueryKey K] [DecidableEq K]

open Adapter
inductive Mark where
  | mask (moved : Bool) | top (moved : Bool) | free (moved : Bool)
  | increment | cap | len | need | width | hash | pred | found | dirs | ptr | slot | next | addr | link | follow
  deriving DecidableEq
inductive Data where
  | row (moved : Bool) | dir (moved : Bool) | touched | linked | filled | taken | offer | stored | swapped
  deriving DecidableEq
abbrev Part := Payload Mark Data
abbrev Slot := Symbol Mark Part
abbrev Frame := Structured Mark Data
def num (k : Mark) : Part := .word (.ref k)
def atom (d : Data) : Slot := .object (.atom d)
def reg (k : Mark) := (num k).symbol
def lit (n : UInt64) : Slot := .word (.lit n)
def idx (x : Request K) := x.index.getD 0

def values (p : Path b) (r : Request K) : Env Mark Data :=
  let t := source p r
  let u := Supply.index t
  let v := Supply.address t r.key p.issued
  { scalar
      | .mask q => mask (initial b q r).cap | .top q => (initial b q r).top.toUInt64 | .free q => (initial b q r).links vacant
      | .increment => r.additional | .cap => r.t.cap.toUInt64 | .len => r.t.len.toUInt64
      | .need => (need r).toUInt64 | .width => (width b r).value.toUInt64
      | .hash => Key.digest r.query | .pred => Read.predWord r.toRequest | .found => (idx r).toUInt64
      | .dirs => (dirs t.cap).toUInt64 | .ptr => (v.offset t.cap).toUInt64 | .slot => u.toUInt64 | .next => Supply.successor t
      | .addr => (dirs t.cap+u).toUInt64 | .link => encode u | .follow => Supply.value t r.key p.issued
    object
      | .row b' => (initial b b' r).row.storage | .dir b' => (initial b b' r).dir.owner
      | .touched => (Supply.firstEdit t r.key p.issued).owner
      | .linked => (Supply.changed t r.key p.issued).owner | .filled => (t.row.put u r.key).storage
      | .taken => (r.t.row.take (idx r)).storage
      | .offer => WordDeque.Resident.value r.query | .stored => WordDeque.Resident.value r.key
      | .swapped => ((r.t.row.take (idx r)).put (idx r) r.query).storage
    policy := r.policy
    memory
      | 0 => r.mem
      | 1 => (proposal b r).mem
      | _ => release (WordDeque.Resident.value r.query) r.mem
    units := units b r }
def model (k : Path b) (x : Group K k) := values k x.val
variable (K) in
abbrev env (k : Path b) := World.structured (model (K:=K) k)
abbrev src {k : Path b} (x : Group K k) : Table K := source k x.val
def mem (k : Path b) := if k.issued then 1 else 0
def index (k : Path b) := if k.reuse then Mark.slot else .top k.issued
def pointer (k : Path b) := if k.issued then Mark.ptr else .pred
def follow (k : Path b) : Number Mark := if k.issued then .ref .follow else .lit 0
def length (k : Path b) := if k.reuse then Mark.top k.issued else .link
def vacancy (k : Path b) := if k.reuse then Mark.next else .free k.issued
def row (k : Path b) := Data.row k.issued
def dir (k : Path b) := Data.dir k.issued
def fields (a c : Data) (m t f : Mark) : Part := .tuple [.atom a,.atom c,num m,num t,num f]
def owner (d : Bool) := fields (.row d) (.dir d) (.mask d) (.top d) (.free d)
def installed (k : Path b) := fields .filled .linked (.mask k.issued) (length k) (vacancy k)
def next (k : Path b) := if k.adds then installed k else owner k.issued
def fee (discard : Bool) (k : Path b) := if discard && k.dup then 2 else mem k
def pat (discard : Bool) (k : Path b) : Pattern Mark Part :=
  let arg := if b then atom .offer else reg .increment
  let ok := accepts b discard k.adds k.ok
  let frame t e := slots b discard e .vacant t arg (lit (flag k.adds))
  ⟨frame (owner false).symbol false,ok,frame (next k).symbol ok,fee discard k⟩

end Vive.Core.Reference.Library.WordSet.Write
