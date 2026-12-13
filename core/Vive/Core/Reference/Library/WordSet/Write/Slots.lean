-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Write.Branch
import Vive.Core.Reference.Library.WordSet.Read.Reader

/-! The caller retains the input key across either ordinary
    exit. During storage growth, row and directory marks name
    both the original and the proposed owner. -/
namespace Vive.Core.Reference.Library.WordSet.Write

open Adapter
inductive Mark where
  | mask (moved : Bool) | top (moved : Bool) | free (moved : Bool)
  | key | cap | len | need | width | hash | pred | found | dirs | ptr | slot | next | addr | link | follow
  deriving DecidableEq
inductive Data where
  | row (moved : Bool) | dir (moved : Bool) | touched | linked | filled | taken
  deriving DecidableEq
abbrev Part := Payload Mark Data
abbrev Slot := Symbol Mark Part
abbrev Frame := Structured Mark Data
def num (k : Mark) : Part := .word (.ref k)
def atom (d : Data) : Slot := .object (.atom d)
def reg (k : Mark) := (num k).symbol
def lit (n : UInt64) : Slot := .word (.lit n)
def idx (x : Request) := x.index.getD 0

def values (p : Path b) (r : Request) : Env Mark Data :=
  let t := source p r
  let u := Supply.index t
  let v := Supply.address t r.key p.issued
  { scalar
      | .mask q => mask (initial b q r).cap | .top q => (initial b q r).top.toUInt64 | .free q => (initial b q r).links vacant
      | .key => r.key | .cap => r.t.cap.toUInt64 | .len => r.t.len.toUInt64
      | .need => (need r).toUInt64 | .width => (width b r).value.toUInt64
      | .hash => hash r.key | .pred => Read.predWord r | .found => (idx r).toUInt64
      | .dirs => (dirs t.cap).toUInt64 | .ptr => (v.offset t.cap).toUInt64 | .slot => u.toUInt64 | .next => Supply.successor t
      | .addr => (dirs t.cap+u).toUInt64 | .link => encode u | .follow => Supply.value t r.key p.issued
    object
      | .row b' => (initial b b' r).row.storage | .dir b' => (initial b b' r).dir.owner
      | .touched => (Supply.firstEdit t r.key p.issued).owner
      | .linked => (Supply.changed t r.key p.issued).owner | .filled => (t.row.put u r.key).storage
      | .taken => (r.t.row.take (idx r)).storage
    policy := r.policy
    memory m := if m=0 then r.mem else (proposal b r).mem
    units := r.t.top }
def model (k : Path b) (x : Group k) := values k x.val
abbrev env (k : Path b) := World.structured (model k)
abbrev src {k : Path b} (x : Group k) : Table := source k x.val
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
def pat (k : Path b) : Pattern Mark Part :=
  ⟨#[(owner false).symbol,reg .key,.vacant,.vacant],true,
    #[(next k).symbol,reg .key,lit (flag (!k.ok)),lit (flag k.adds)],mem k⟩

end Vive.Core.Reference.Library.WordSet.Write
