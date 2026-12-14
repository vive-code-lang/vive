-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerSet.Erase
import Vive.Core.Reference.Library.SetProbe.Reader
import Vive.Core.Reference.Library.OwnerKey.Hash

/-! Follow the structural hash and the borrowed chain search.
    A match lends, transfers or releases the resident allocation. -/
namespace Vive.Core.Reference.Library.OwnerSet.Borrow
open Adapter
open OwnerKey (Key)

inductive Query where | has | get | take | erase

def spec (q : Query) (x : Request) : Call :=
  let make (input : Slots) (ok : Bool) (out : Slots) (mem : Memory) : Call :=
    ⟨input,x.mem,x.policy,x.probe.work,ok,out,mem⟩
  let view := some (Value.reference x.table.owner)
  let key := some x.key.view
  let hit := x.hit
  match q with
  | .has => make #[view,key,none] true #[view,key,word (if hit.isSome then 1 else 0)] x.mem
  | .get => make #[view,key,none] hit.isSome #[view,key,hit.map Key.view] x.mem
  | .take => make #[some x.table.owner,key,none] hit.isSome #[some x.erase.owner,key,hit.map Key.owner] x.mem
  | .erase => make #[some x.table.owner,key] hit.isSome #[some x.erase.owner,key]
      ((hit.map fun y => Reference.release y.owner x.mem).getD x.mem)

private def compare? [DecidableEq Instr] (p : Checked) : SetProbe.Compare keys p := fun q => do
  let c ← OwnerKey.Equal.certify? q
  return ⟨⟨7,6⟩,fun x => by
    change Returns p _ (7+6*x.key.cells.size) _ _ _ _ _
    rw [Nat.add_comm 7]
    exact OwnerKey.Equal.Certificate.compares c.down x.item x.key 1⟩

inductive Mark where | mask | hash | top | free | pred | idx deriving DecidableEq
inductive Obj where | cells | meta | key | item | after deriving DecidableEq
private abbrev Part := Payload Mark Obj
private abbrev Slot := Symbol Mark Part
private def ref (x : Obj) : Slot := .object (.ref (.atom x))
private def reg (x : Mark) : Slot := .word (.ref x)
private def found (x : Request) := x.index.isSome
private abbrev Input (b) := Sample found b
private def env (b : Bool) (x : Input b) : Env Mark Obj where
  scalar
    | .mask => WordSet.mask x.val.table.cap | .hash => x.val.key.hash
    | .top => x.val.table.top.toUInt64 | .free => x.val.table.dir.links WordSet.vacant
    | .pred => (SetProbe.begin_ x.val.probe).position | .idx => (x.val.index.getD 0).toUInt64
  object
    | .cells => x.val.table.row.storage | .meta => x.val.table.dir.owner
    | .key => x.val.key.owner | .item => (x.val.get (x.val.index.getD 0)).owner
    | .after => x.val.erase.owner
  policy := x.val.policy
  memory m := if m=0 then x.val.mem else Reference.release (x.val.get (x.val.index.getD 0)).owner x.val.mem
  units := x.val.probe.work

private abbrev world b := World.structured (env b)
private theorem pick (x : Input b) : x.val.index=if b then some (x.val.index.getD 0) else none := by
  have h : x.val.index.isSome=b := x.property
  cases b <;> cases e : x.val.index <;> simp_all

private def frame (pred idx item : Slot) :=
  #[ref .cells,ref .meta,reg .mask,ref .key,reg .hash,pred,idx,item]
private def findIn := frame .vacant .vacant .vacant
private def findOut (b : Bool) :=
  frame (reg .pred) (if b then reg .idx else .vacant) (if b then ref .item else .vacant)
private theorem render (x : Input b) : (SetProbe.spec x.val.probe).out=(world b x).slots (findOut b) := by
  change SetProbe.args x.val.probe _ (SetProbe.argIndex x.val.index) (SetProbe.loan x.val.probe x.val.index)=_
  rw [pick x]
  cases b <;> rfl

private def calls [DecidableEq Instr] (b : Bool) (p : Checked) : Summarize (world b) p := fun q f m => do
  if h : f=#[ref .key,.word (.lit 0)] ∧ m=0 then
    let c ← OwnerKey.Hash.read? (some 0) p q
    return ⟨true,#[ref .key,reg .hash],m,c.cost,false,fun x => by
      rw [h.1,h.2]
      have when_ : x.val.key.cells.size ≤ x.val.probe.work := Nat.le_add_right ..
      exact (c.executes ⟨x.val.key,x.val.policy,x.val.mem⟩).extend (c.cost.mono when_),by intro h;contradiction⟩
  if h : f=findIn ∧ m=0 then
    let c ← SetProbe.certify? (compare? p) q
    return ⟨b,findOut b,m,c.cost,false,fun x => by
      have run_ := c.executes x.val.probe
      have ok : (SetProbe.spec x.val.probe).ok=b := x.property
      unfold Call.runs at run_
      rw [ok,render] at run_
      rw [h.1,h.2]
      exact run_,by intro h;contradiction⟩
  none

private def original : Part := .tuple [.atom .cells,.atom .meta,.word (.ref .mask),.word (.ref .top),.word (.ref .free)]
private def owner (edited : Bool) := if edited then Symbol.object (.atom Obj.after) else original.symbol
private def takeFrame (done : Bool) : Structured Mark Obj :=
  #[owner done,reg .pred,reg .idx,if done then .object (.atom .item) else .vacant]

private def take? (p : Checked) (b : Bool) : Summarize (world b) p := match b with
  | false => fun _ _ _ => none
  | true => fun q f m => do
    if h : f=takeFrame false ∧ m=0 then
      let c ← SetProbe.Take.certify? Value p q
      return ⟨true,takeFrame true,0,⟨c.cost.fixed,0⟩,false,fun x => by
        have hit : x.val.index=some (x.val.index.getD 0) := pick x
        have run_ := c.executes (x.val.physical _ hit)
        simp only [Call.runs,SetProbe.Take.spec,x.val.restored hit] at run_
        have price : (Cost.mk c.cost.fixed 0).bound (world true x).units=c.cost.bound 0 := by simp [Cost.bound]
        dsimp only;rw [h.1,h.2,price];exact run_,by intro h;contradiction⟩
    none

private def primitive (b : Bool) (op : Op) (f : Structured Mark Obj) (m : Nat) :
    Option (Adapter.Effect (world b) op f m) := match op with
  | .drop j =>
    if h : f.object? j=some (.atom .item) ∧ m=0 then
      some ⟨true,f.set! j .vacant,1,fun x => by
        have src : liveAt ((world b x).slots f) j=.ok (x.val.get (x.val.index.getD 0)).owner :=
          (world b x).held h.1
        simp only [runOp,src,Env.put,h.2,bind,Except.bind,pure,Except.pure];rfl⟩
    else structured? (env b) (.drop j) f m
  | op => structured? (env b) op f m

private def pat (q : Query) (b : Bool) : Pattern Mark Part :=
  let view := Symbol.object (.ref original)
  let key := ref .key
  match q with
  | .has => ⟨#[view,key,.vacant],true,#[view,key,.word (.lit (if b then 1 else 0))],0⟩
  | .get => ⟨#[view,key,.vacant],b,#[view,key,if b then ref .item else .vacant],0⟩
  | .take => ⟨#[owner false,key,.vacant],b,#[owner b,key,if b then .object (.atom .item) else .vacant],0⟩
  | .erase => ⟨#[owner false,key],b,#[owner b,key],if b then 1 else 0⟩

private theorem meaning (q : Query) (b : Bool) (x : Input b) : (pat q b).eval (world b x)=spec q x.val := by
  unfold spec
  rw [←x.val.matching,pick x]
  cases b
  · have absent : x.val.index=none := pick x
    have stay : x.val.erase=x.val.table := by rw [Request.erase,absent]
    rw [stay];cases q <;> rfl
  · cases q <;> rfl

def paths [DecidableEq Instr] (q : Query) (p : Checked) : Cases (spec q) Bool Mark Part p :=
  ⟨[false,true],by decide,found,world,pat q,meaning q,fun b =>
    {worker:=fun w f m => calls b p w f m <|> take? p b w f m,primitive:=primitive b}⟩
def certify? [DecidableEq Instr] (q : Query) (p : Checked) (proc : CheckedProc) := (paths q p).certify? proc
end Vive.Core.Reference.Library.OwnerSet.Borrow
