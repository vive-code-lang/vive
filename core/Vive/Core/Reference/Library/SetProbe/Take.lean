-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Directory.Operations
import Vive.Core.Reference.Library.WordSet.Forest
import Vive.Core.Reference.Library.WordDeque.Image.Update
import Vive.Core.Reference.Library.Adapter.Cases
import Vive.Core.Reference.Library.Adapter.Structure

/-! Splice the resident out of its chain, prepend the hole to the
    free list and transfer the actual payload without releasing it. -/
namespace Vive.Core.Reference.Library.SetProbe.Take
open Adapter
open WordSet (Directory Addr mask dirs encode limit vacant cap_fit)
open WordDeque (Resident Image)

structure Input (α : Type) [Resident α] where
  row : Image α
  dir : Directory
  top : Nat
  pos : Addr
  idx : Nat
  value : α
  fits : dir.cap≤limit
  pred : pos.backed dir.cap
  inside : idx<dir.cap
  width : row.cap=dir.cap
  item : row.cell idx=some value
  policy : RunPolicy
  mem : Memory
  bucket : UInt64 := 0

variable {α : Type} [Resident α]
def Input.ptr (x : Input α) := (x.pos.offset x.dir.cap).toUInt64
def Input.detached (x : Input α) := x.dir.detach x.pos x.idx
def Input.threaded (x : Input α) := x.dir.thread x.pos x.idx
def Input.before (x : Input α) :=
  Value.record [x.row.storage,x.dir.owner,.word (mask x.dir.cap),.word x.top.toUInt64,.word (x.dir.links vacant)]
def Input.after (x : Input α) :=
  Value.record [(x.row.take x.idx).storage,x.threaded.owner,.word (mask x.dir.cap),.word x.top.toUInt64,.word (encode x.idx)]
def spec (x : Input α) : Call :=
  let args := fun row item => #[some row,word x.ptr,word x.idx.toUInt64,item]
  ⟨args x.before none,x.mem,x.policy,0,true,args x.after (some (Resident.value x.value)),x.mem⟩

inductive Mark where | mask | top | free | ptr | idx | dirs | addr | link | follow | bucket deriving DecidableEq
inductive Data where | old | taken | dir | edit | done | item deriving DecidableEq
private abbrev Part := Payload Mark Data
private abbrev Slot := Symbol Mark Part
private abbrev Frame := Structured Mark Data
private def num (t : Mark) : Part := .word (.ref t)
private def atom (d : Data) : Slot := .object (.atom d)
private def reg (t : Mark) := (num t).symbol
private def owner (edit : Bool) : Part :=
  .tuple [.atom (if edit then .taken else .old),.atom (if edit then .done else .dir),
    num .mask,num .top,num (if edit then .link else .free)]
private def frame (done : Bool) : Frame := #[(owner done).symbol,reg .ptr,reg .idx,if done then atom .item else .vacant]
private def env (x : Input α) : Env Mark Data where
  scalar
    | .mask => mask x.dir.cap | .top => x.top.toUInt64 | .free => x.dir.links vacant
    | .ptr => x.ptr | .idx => x.idx.toUInt64 | .dirs => (dirs x.dir.cap).toUInt64
    | .addr => (dirs x.dir.cap+x.idx).toUInt64 | .link => encode x.idx | .follow => x.dir.links (.link x.idx)
    | .bucket => x.bucket
  object
    | .old => x.row.storage | .taken => (x.row.take x.idx).storage | .item => Resident.value x.value
    | .dir => x.dir.owner | .edit => x.detached.owner | .done => x.threaded.owner
  memory _ := x.mem
  policy := x.policy
private abbrev world (α : Type) [Resident α] := World.structured (env (α:=α))

variable {f : Frame}
private theorem held (x : Input α) (h : f.object? i=some (.atom .dir)) :
    liveAt ((world α x).slots f) i=.ok x.dir.owner := (world α x).held h
private theorem load (x : Input α) (h : f.object? i=some (.atom .dir)) (a : f.number? p=some (.ref .addr)) :
    let e := world α x
    runOp policy (e.slots f) m (.load j i p)=.ok ⟨true,e.slots (f.set! j (reg .follow)),m⟩ := by
  have v := Directory.load (p:=.link x.idx) (j:=i) (k:=j) (m:=m) (policy:=policy)
    (.inl (held x h)) x.fits x.inside ((world α x).arg a)
  dsimp only;rw [v,Env.put];rfl

private theorem detach (x : Input α) (h : f.object? i=some (.atom .dir))
    (a : f.number? p=some (.ref .ptr)) (b : f.number? q=some (.ref .follow)) :
    let e := world α x
    runOp policy (e.slots f) m (.store i p q)=.ok ⟨true,e.slots (f.set! i (atom .edit)),m⟩ := by
  have v := Directory.store (held x h) (m:=m) (policy:=policy) x.fits x.pred ((world α x).arg a) ((world α x).arg b)
  dsimp only;rw [v,Env.put];rfl

private theorem prepend (x : Input α) (h : f.object? i=some (.atom .edit))
    (a : f.number? p=some (.ref .addr)) (b : f.number? q=some (.ref .free)) :
    let e := world α x
    runOp policy (e.slots f) m (.store i p q)=.ok ⟨true,e.slots (f.set! i (atom .done)),m⟩ := by
  have ready : liveAt ((world α x).slots f) i=.ok x.detached.owner := (world α x).held h
  have v := Directory.store (p:=.link x.idx) ready (m:=m) (policy:=policy)
    x.fits x.inside ((world α x).arg a) ((world α x).arg b)
  dsimp only;rw [v,Env.put];rfl

private theorem take (x : Input α) (h : f.object? i=some (.atom .old)) (a : f.number? p=some (.ref .idx)) :
    let e := world α x
    runOp policy (e.slots f) m (.stake i p j)=.ok ⟨true,e.slots ((f.set! i (atom .taken)).set! j (atom .item)),m⟩ := by
  have row : Image.Holds ((world α x).slots f) i x.row := .inl ((world α x).held h)
  have idx : Image.Address ((world α x).slots f) p x.idx :=
    .ofWord ((world α x).arg a) (Nat.lt_trans x.inside (cap_fit x.fits))
  have inside : x.idx<x.row.cap := by rw [x.width];exact x.inside
  dsimp only;rw [row.take idx inside x.item,Env.put,Env.put];rfl

private def loan : Slot := .object (.ref (.atom .item))
private theorem read (x : Input α) (h : f.object? i=some (.ref (.atom .old))) (a : f.number? p=some (.ref .idx)) :
    let e := world α x
    runOp policy (e.slots f) m (.borrowCell j i p)=.ok ⟨true,e.slots (f.set! j loan),m⟩ := by
  have row : Image.Holds ((world α x).slots f) i x.row := .inr ((world α x).held h)
  have inside : x.idx<x.row.cap := by rw [x.width];exact x.inside
  have elem : x.row.cells[x.idx.toUInt64.toNat]?=some (some (Resident.value x.value)) := by
    rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans x.inside (cap_fit x.fits)),x.row.read _ inside,x.item];rfl
  dsimp only;rw [row.borrow ((world α x).arg a) elem,Env.put];rfl

private def primitive (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (world α) op f m) :=
  match op with
  | .load j i p =>
    if h : f.object? i=some (.atom .dir) ∧ f.number? p=some (.ref .addr) then
      some ⟨true,f.set! j (reg .follow),m,fun x => load x h.1 h.2⟩ else none
  | .store i p q =>
    if h : f.object? i=some (.atom .dir) ∧ f.number? p=some (.ref .ptr) ∧ f.number? q=some (.ref .follow) then
      some ⟨true,f.set! i (atom .edit),m,fun x => detach x h.1 h.2.1 h.2.2⟩
    else if h : f.object? i=some (.atom .edit) ∧ f.number? p=some (.ref .addr) ∧ f.number? q=some (.ref .free) then
      some ⟨true,f.set! i (atom .done),m,fun x => prepend x h.1 h.2.1 h.2.2⟩ else none
  | .borrowCell j i p =>
    if h : f.object? i=some (.ref (.atom .old)) ∧ f.number? p=some (.ref .idx) then
      some ⟨true,f.set! j loan,m,fun x => read x h.1 h.2⟩ else none
  | .stake i p j =>
    if h : f.object? i=some (.atom .old) ∧ f.number? p=some (.ref .idx) then
      some ⟨true,(f.set! i (atom .taken)).set! j (atom .item),m,fun x => take x h.1 h.2⟩ else none
  | op => structured? env op f m

private theorem size (c : Nat) : mask c+1=(dirs c).toUInt64 := by simp [mask]
private def reader (p : Checked) : Reader (world α) p where
  primitive := primitive
  calculate op a b := match op,a,b with
    | .add,.ref .mask,.lit n => if h : n=1 then some ⟨.ref .dirs,fun _ => by subst n;exact size _⟩ else none
    | .add,.ref .idx,.lit n => if h : n=1 then some ⟨.ref .link,fun _ => by subst n;exact (UInt64.ofNat_add ..).symm⟩ else none
    | .add,.ref .dirs,.ref .idx => some ⟨.ref .addr,fun _ => (UInt64.ofNat_add ..).symm⟩
    | _,_,_ => none

def certify? (α : Type) [Resident α] (p : Checked) (q : CheckedProc) : Option (Implementation (spec (α:=α)) p q) := do
  let c ← (reader (α:=α) p).check q (frame false) (frame true) true
  return ⟨c.cost,c.executes⟩

/-- A filter keeps the predecessor when taking and advances to the
    successor link when keeping the resident. -/
inductive Action where | item | keep | take
def Input.next (x : Input α) := (dirs x.dir.cap+x.idx).toUInt64
def Input.scan (x : Input α) (t : Value) (at_ : UInt64) :=
  Value.record [t,.word x.bucket,.word at_]
def Input.probe (x : Input α) :=
  Value.record [x.scan x.before x.ptr,.word x.idx.toUInt64,.word x.next]

def action (op : Action) (x : Input α) : Call :=
  let done := fun args out => Call.mk args x.mem x.policy 0 true out x.mem
  let item := Resident.value x.value
  let src := some (.reference x.probe)
  match op with
  | .item => done #[src,none] #[src,some (.reference item)]
  | .keep => done #[some x.probe,none] #[none,some (x.scan x.before x.next)]
  | .take => done #[some x.probe,none,none] #[none,some (x.scan x.after x.ptr),some item]

private def filterFrame (op : Action) (out : Bool) : Frame :=
  let scan := fun edited at_ => Payload.tuple [owner edited,num .bucket,num at_]
  let probe := Payload.tuple [scan false .ptr,num .idx,num .addr]
  match op with
  | .item => #[(Payload.ref probe).symbol,if out then loan else .vacant]
  | .keep => if out then #[.vacant,(scan false .addr).symbol] else #[probe.symbol,.vacant]
  | .take => if out then #[.vacant,(scan true .ptr).symbol,atom .item] else #[probe.symbol,.vacant,.vacant]

def action? (α : Type) [Resident α] (op : Action) (p : Checked) (q : CheckedProc) :
    Option (Implementation (action (α:=α) op) p q) := do
  let c ← (reader (α:=α) p).check q (filterFrame op false) (filterFrame op true) true
  return ⟨c.cost,fun x => by cases op <;> exact c.executes x⟩

end Vive.Core.Reference.Library.SetProbe.Take
