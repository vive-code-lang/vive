-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Read.Model

/-! Symbolic representations before and after a successful
    unlink. The new owner includes the detached slot at the
    head of its free list. -/
namespace Vive.Core.Reference.Library.WordSet.Read

open Adapter
variable {K : Type} [Key K] [QueryKey K] [DecidableEq K]
inductive Data where | old | taken | dir | done | needle | resident
  deriving DecidableEq
inductive Mark where | hash | mask | top | free | len | cap | ptr | idx | link
  deriving DecidableEq
abbrev Part := Payload Mark Data
abbrev Slot := Symbol Mark Part
abbrev Frame := Structured Mark Data
def num (t : Mark) : Part := .word (.ref t)
def reg (t : Mark) := (num t).symbol
def lit (n : UInt64) : Slot := .word (.lit n)
def val (ref : Bool) (p : Part) := (if ref then Payload.ref p else p).symbol
def key (r : Bool) := val r (.atom .needle)
def held (r : Bool) := val r (.atom .resident)
def owner (edit : Bool) : Part :=
  .tuple [.atom (if edit then .taken else .old),.atom (if edit then .done else .dir),
          num .mask,num .top,num (if edit then .link else .free)]
def model (x : Request K) : Env Mark Data :=
  let t := x.t
  let i := idx x
  {scalar
    | .hash => Key.digest x.query | .mask => mask t.cap | .top => t.top.toUInt64 | .free => t.links vacant
    | .len => t.len.toUInt64 | .cap => t.cap.toUInt64 | .ptr => predWord x | .idx => i.toUInt64
    | .link => encode i
   object
    | .old => t.row.storage | .taken => (t.row.take i).storage
    | .dir => t.dir.owner | .done => (threaded t x.key i).owner
    | .needle => WordDeque.Resident.value x.query | .resident => WordDeque.Resident.value x.key
   memory
    | 0 => x.mem
    | 1 => release t.owner x.mem
    | _ => release (WordDeque.Resident.value x.key) x.mem
   units := x.work
   policy := x.policy}
def env (b : Bool) (x : Input b K) := model x.val
variable (K) in
abbrev world (b : Bool) := World.structured (env (K:=K) b)

theorem encode_owner (x : Request K) : (owner false).value (model x)=x.t.owner := rfl
theorem deleted (b) (x : Input b K) : (owner b).value (model x.val)=(erase x.val.t x.val.key).owner := by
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

def opts (b : Bool) (s : Slot) := if b then s else .vacant
def fields (q : Query) (b out : Bool) : Frame :=
  let t := (owner false).symbol
  let ref := val true (owner false)
  let keep := (owner (out && b)).symbol
  match q with
  | .len => #[ref,opts out (reg .len)]
  | .cap => #[ref,opts out (reg .cap)]
  | .drop => #[opts (!out) t]
  | .contains => #[ref,key true,opts out (lit (flag b))]
  | .get => #[ref,key true,opts (out && b) (held true)]
  | .erase => #[keep,key true]
  | .take => #[keep,key true,opts (out && b) (held false)]
def pattern (q : Query) (b : Bool) : Pattern Mark Part :=
  let m := match q with | .drop => 1 | .erase => if b then 2 else 0 | _ => 0
  ⟨fields q b false,status q b,fields q b true,m⟩
theorem meaning (q : Query) (b) (x : Input b K) : (pattern q b).eval (world K b x) = spec q x.val := by
  have e : x.val.has=b := x.property
  have del := deleted b x
  simp only [spec,body,final,e,←del]
  cases q <;> cases b <;> rfl

end Vive.Core.Reference.Library.WordSet.Read
