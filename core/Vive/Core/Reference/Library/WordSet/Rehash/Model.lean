-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Rehash.Build
import Vive.Core.Reference.Library.WordDeque.Image.Growth

/-! Dense growth requests a replacement directory followed
    by a sparse extension. Compaction instead creates two new
    allocations. Publication follows both successful requests. -/
namespace Vive.Core.Reference.Library.WordSet.Rehash
variable {K : Type} [Key K]

open Adapter
structure Input (K : Type := UInt64) [Key K] where
  t : Table K
  valid : t.Valid
  cap : Nat
  enough : t.len ≤ cap
  fits : cap ≤ limit
  mem : Memory
  policy : RunPolicy
inductive Mode where | compact (growing : Bool) | extend
  deriving DecidableEq
def Mode.dense : Mode → Bool | .extend => true | .compact _ => false

inductive Status where | keep | dir | row | alloc (growing : Bool) | move (mode : Mode)
  deriving DecidableEq
def Status.grows : Status → Bool
  | .keep => false
  | .alloc b | .move (.compact b) => b
  | _ => true
def Status.moves : Status → Bool | .move _ => true | _ => false
def Status.ok : Status → Bool | .keep | .move _ => true | _ => false
def Status.dense : Status → Bool | .dir | .row => true | .move k => k.dense | _ => false
def Status.granted : Status → Bool | .row => true | .move k => k.dense | _ => false
def all : List Status :=
  [.keep,.dir,.row,.alloc true,.alloc false,.move .extend,.move (.compact true),.move (.compact false)]
theorem covers (s : Status) : s∈all := by
  cases s <;> simp [all]
  case move k => cases k <;> simp

structure Outcome (K : Type := UInt64) [Key K] where
  ok : Bool
  t : Table K
  mem : Memory
def Input.job (x : Input K) : Alloc.Input := ⟨x.cap,x.fits,x.mem,x.policy⟩
def Input.dir (x : Input K) := Alloc.dir x.job
def Input.directory (x : Input K) := Alloc.after x.job
def Input.grow (x : Input K) := Reference.request x.policy x.directory (x.cap-x.t.cap)
def Input.dense (x : Input K) := x.t.holes=[]
instance (x : Input K) : Decidable x.dense := inferInstanceAs (Decidable (_ = _))
def Input.status (x : Input K) : Status :=
  if x.cap=x.t.cap then .keep
  else if x.t.cap<x.cap ∧ x.dense then
    if (Alloc.directory x.job).1 then if x.grow.1 then .move .extend else .row else .dir
  else
    let growing := decide (x.t.cap<x.cap)
    if Alloc.ok x.job then .move (.compact growing) else .alloc growing
def Input.first (x : Input K) (dense : Bool) : Table K :=
  if dense then Table.blank x.cap x.dir.id else Alloc.table x.job K
def Input.staged (x : Input K) (dense : Bool) := if dense then x.grow.2 else Alloc.final x.job
def Input.copied (x : Input K) (dense : Bool) := build (x.first dense) x.t.slots
def Input.release (x : Input K) (dense : Bool) (m : Memory) :=
  Reference.release x.t.dir.owner (if dense then m else Alloc.charge m x.t.cap)
def Input.outcome (x : Input K) : Status → Outcome K
  | .keep => ⟨true,x.t,x.mem⟩
  | .dir => ⟨false,x.t,x.directory⟩
  | .row => ⟨false,x.t,Reference.release x.dir.owner x.grow.2⟩
  | .alloc _ => ⟨false,x.t,Alloc.final x.job⟩
  | .move k => ⟨true,x.copied k.dense,x.release k.dense (x.staged k.dense)⟩
def Input.result (x : Input K) := x.outcome x.status
def args (t : Table K) (cap : Nat) :=
  #[some t.row.storage,some t.dir.owner,word (mask t.cap),word t.top.toUInt64,word (t.links vacant),word cap.toUInt64]
/-- Each live key is hashed once. A hole only advances the scan. -/
def charge (v : Option K) := (v.map Key.work).getD 0
def work (xs : Cells K) := xs.length + ((values xs).map Key.work).sum

theorem step (v : Option K) (xs : Cells K) :
    work (v::xs)=charge v+1+work xs := by
  cases v <;> simp [work,charge] <;> omega

@[simp] theorem word_work (xs : Cells) : work xs=xs.length := by
  induction xs with
  | nil => rfl
  | cons v vs ih => rw [step,ih];cases v <;> simp [charge,Key.work,Nat.add_comm]

def spec (x : Input K) : Call := ⟨args x.t x.cap,x.mem,x.policy,work x.t.slots,x.result.ok,args x.result.t x.cap,x.result.mem⟩

theorem Input.blank (x : Input K) (d) : x.first d = Table.blank x.cap (x.first d).dir.id := by cases d <;> rfl
theorem Input.starts (x : Input K) (d) : Building (x.first d) x.t.slots := by rw [x.blank d]; exact Rehash.starts x.valid _ x.fits x.enough _
@[simp] theorem Input.width (x : Input K) (d) : (x.first d).cap=x.cap := by cases d <;> rfl
theorem Input.end_ (x : Input K) (d) : Building (x.copied d) [] := (x.starts d).finish
theorem Input.newCap (x : Input K) (d) : (x.copied d).cap=x.cap := by simp [copied]
theorem Input.items (x : Input K) (d) : (x.copied d).items=x.t.items := by
  rw [copied,Rehash.copied (x.starts d),x.blank d]; rfl
theorem Input.slots (x : Input K) (d) : (x.copied d).slots=x.t.items.map some := by
  rw [copied,order (x.starts d),x.blank d]; rfl
structure Facts (x : Input K) (s : Status) : Prop where
  same : s=.keep ↔ x.cap=x.t.cap
  grows : decide (x.t.cap<x.cap)=s.grows
  dense : s.grows → decide x.dense=s.dense
  first : s.dense → (Alloc.directory x.job).1=s.granted
  second : s.granted → x.grow.1=s.moves
  sparse : s≠.keep → s.dense=false → Alloc.ok x.job=s.moves

theorem facts (x : Input K) : Facts x x.status := by
  unfold Input.status
  repeat' split
  all_goals constructor <;> simp_all [Status.dense,Status.granted,Status.moves,Status.grows,Mode.dense]

theorem same (x : Input K) : x.status=.keep ↔ x.cap=x.t.cap := (facts x).same
theorem keeps (x : Input K) (h : x.cap=x.t.cap) : x.result=⟨true,x.t,x.mem⟩ := by rw [Input.result,(same x).mpr h]; rfl

theorem represents (x : Input K) : x.result.t.Valid ∧ x.result.t.items=x.t.items := by
  unfold Input.result
  cases x.status <;> first | exact ⟨x.valid,rfl⟩ | exact ⟨(x.end_ _).valid,x.items _⟩
theorem success (x : Input K) (yes : x.result.ok) : x.result.t.cap=x.cap := by
  unfold Input.result at *
  cases h : x.status <;> rw [h] at yes <;> first
    | exact ((same x).mp h).symm
    | contradiction
    | exact x.newCap _
theorem refused (x : Input K) (no : x.result.ok=false) : x.result.t=x.t := by
  unfold Input.result at *
  cases h : x.status <;> rw [h] at no <;> first | rfl | contradiction
theorem packed (x : Input K) (moved : x.cap≠x.t.cap) (ok : x.result.ok) :
    x.result.t.slots=x.t.items.map some ∧ x.result.t.holes=[] := by
  unfold Input.result at *
  cases h : x.status <;> rw [h] at ok <;> first
    | exact False.elim (moved ((same x).mp h))
    | contradiction
    | exact ⟨x.slots _,(x.end_ _).dense⟩

end Vive.Core.Reference.Library.WordSet.Rehash
