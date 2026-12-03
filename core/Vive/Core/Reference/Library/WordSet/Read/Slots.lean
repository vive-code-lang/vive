-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Read.Model

/-! Symbolic representations before and after a successful
    unlink. The new owner includes the detached slot at the
    head of its free list. -/
namespace Vive.Core.Reference.Library.WordSet.Read

open Adapter
inductive Data where | old | taken | dir | edit | done
  deriving DecidableEq
inductive Mark where | key | hash | mask | top | free | len | cap | ptr | idx | dirs | addr | link | follow
  deriving DecidableEq
abbrev Part := Payload Mark Data
abbrev Slot := Symbol Mark Part
abbrev Frame := Structured Mark Data
def num (t : Mark) : Part := .word (.ref t)
def atom (d : Data) : Slot := .object (.atom d)
def reg (t : Mark) := (num t).symbol
def lit (n : UInt64) : Slot := .word (.lit n)
def val (ref : Bool) (p : Part) := (if ref then Payload.ref p else p).symbol
def key (r : Bool) := val r (num .key)
def owner (edit : Bool) : Part :=
  .tuple [.atom (if edit then .taken else .old),.atom (if edit then .done else .dir),
          num .mask,num .top,num (if edit then .link else .free)]
def model (x : Request) : Env Mark Data :=
  let t := x.t
  let i := idx x
  {scalar
    | .key => x.key | .hash => hash x.key | .mask => mask t.cap | .top => t.top.toUInt64 | .free => t.links vacant
    | .len => t.len.toUInt64 | .cap => t.cap.toUInt64 | .ptr => predWord x | .idx => i.toUInt64
    | .dirs => (dirs t.cap).toUInt64 | .addr => (dirs t.cap+i).toUInt64 | .link => encode i | .follow => t.links (.link i)
   object
    | .old => t.row.storage | .taken => (t.row.take i).storage
    | .dir => t.dir.owner | .edit => (unthread t x.key i).owner | .done => (threaded t x.key i).owner
   memory m := if m=0 then x.mem else t.dispose x.mem
   units := t.top
   policy := x.policy}
def env (b : Bool) (x : Input b) := model x.val
abbrev world (b : Bool) := World.structured (env b)

theorem encode_owner (x : Request) : (owner false).value (model x)=x.t.owner := rfl
theorem deleted (b) (x : Input b) : (owner b).value (model x.val)=(erase x.val.t x.val.key).owner := by
  cases b
  · rw [keep _ (absent x)]; rfl
  · let t := x.val.t
    let w := x.val.key
    let i := idx x.val
    have h : place? t w = some i := found_ x
    have a := directory x.val.valid h
    have link_ : (erase t w).links vacant = encode i := by
      change (erase t w).dir.links vacant=_
      rw [a]; simp only [Directory.set,same]
    have backing : (erase t w).dir.owner=(threaded t w i).owner := by rw [a,Directory.free]
    change _ = (erase t w).owner
    rw [Table.owner,cap_erase,top_erase,returned x.val.valid h,backing,link_]; rfl

def result (q : Query) (b : Bool) : Slot := match q with
  | .len => reg .len | .capacity => reg .cap | .contains => lit (flag b)
  | .take => if b then reg .key else lit 0 | _ => lit 0
def slots (q : Query) (p a b : Slot) := if q.keyed then #[p,reg .key,a,b] else #[p,a,b]
def pattern (q : Query) (hit : Bool) : Pattern Mark Part :=
  let input := val q.shared (owner false)
  let output := if q=.release then .vacant else val q.shared (owner (q.erases && hit))
  ⟨slots q input .vacant .vacant,true,slots q output (lit (flag (q.erases && !hit))) (result q hit),if q=.release then 1 else 0⟩
theorem meaning (q : Query) (b) (x : Input b) : (pattern q b).eval (world b x) = q.spec x.val := by
  have eq : x.val.has=b := x.property
  have del := deleted b x
  cases q <;> first
    | rfl
    | (simp [Query.spec,Query.out,Query.result,Query.value,Query.after,Query.erases,Query.shared,Query.tag,eq,←del]; cases b <;> rfl)

end Vive.Core.Reference.Library.WordSet.Read
