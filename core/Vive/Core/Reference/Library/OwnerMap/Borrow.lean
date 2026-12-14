-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerMap.Probe
import Vive.Core.Reference.Library.OwnerMap.Erase
import Vive.Core.Reference.Library.WordMap.Remove.Close.Kernel
import Vive.Core.Reference.Library.MapProbe.Borrow

/-! The symbolic path distinguishes the query from the stored key,
    even when they have equal contents. -/
namespace Vive.Core.Reference.Library.OwnerMap.Borrow
open Adapter
open WordMap.Remove

inductive Mode where
  | query (q : MapProbe.Borrow.Query)
  | remove (pair : Bool)

def Mode.copies : Mode → Bool
  | .query .copy => true
  | _ => false

structure Request where
  table : Table
  valid : table.Valid
  read : Pair → Value
  key : OwnerKey.Key
  policy : RunPolicy
  mem : Memory
def Request.contents (x : Request) (q : Mode) := if q.copies then wordValue else x.read
def Request.hit (x : Request) := (x.table.search x.key).get
def Request.resident (x : Request) := x.hit.getD ⟨x.key,0⟩
def Request.cursor (x : Request) := (x.table.search x.key).cursor
def Request.taken (x : Request) := x.table.put x.cursor none
def Request.done (x : Request) := WordMap.Remove.erased x.table x.cursor
def Request.units (x : Request) : Mode → Nat
  | .query _ => x.table.work x.key
  | .remove _ => max (x.table.work x.key) x.table.width

def spec (q : Mode) (x : Request) : Call :=
  let read := x.contents q
  let units := x.units q
  match q with
  | .query kind => MapProbe.Borrow.call kind (.reference (x.table.owner read)) x.key.view
      (x.hit.map (Pair.fields read)) x.policy x.mem units
  | .remove pair =>
    let fields := fun table item value =>
      if pair then #[some table,some x.key.view,item,value] else #[some table,some x.key.view,value]
    let key := x.hit.map (·.key.owner)
    ⟨fields (x.table.owner read) none none,x.mem,x.policy,units,x.hit.isSome,
      fields ((x.table.erase x.key).owner read) key (x.hit.map read),
      if pair then x.mem else (key.map (Reference.release · x.mem)).getD x.mem⟩

inductive W where | mask | hash | cursor | value | hole deriving DecidableEq
inductive V where | cells | query | key | value | taken | repaired deriving DecidableEq
private def found (x : Request) := x.hit.isSome
private abbrev Input (b) := Sample found b
private def env (q : Mode) (b : Bool) (x : Input b) : Env W V where
  scalar
    | .mask => WordMap.mask x.val.table.width | .hash => x.val.key.hash
    | .cursor => x.val.cursor.toUInt64 | .hole => x.val.done.hole.toUInt64
    | .value => x.val.resident.value
  object
    | .cells => x.val.table.storage (x.val.contents q) | .query => x.val.key.owner
    | .key => x.val.resident.key.owner | .value => x.val.read x.val.resident
    | .taken => x.val.taken.storage (x.val.contents q)
    | .repaired => x.val.done.table.storage (x.val.contents q)
  policy := x.val.policy
  memory m := if m=0 then x.val.mem else Reference.release x.val.resident.key.owner x.val.mem
  units := x.val.units q

private abbrev world q b := World.structured (env q b)
private abbrev Part := Payload W V
private def value (q : Mode) : Part := if q.copies then .word (.ref .value) else .atom .value
private def bucket (q : Mode) : Part := .tuple [.word (.ref .hash),.atom .key,value q]
private def map (done : Bool) : Part := .tuple [.atom (if done then .repaired else .cells),.word (.ref .mask)]
private theorem pick (x : Input b) : x.val.hit=if b then some x.val.resident else none := by
  have h : x.val.hit.isSome=b := x.property
  cases b <;> cases e : x.val.hit <;> simp_all [Request.resident]

private def args : Structured W V :=
  #[.object (.ref (.atom .cells)),.word (.ref .mask),.object (.ref (.atom .query)),.vacant,.vacant,.vacant]
private def out (q : Mode) (b : Bool) : Structured W V :=
  #[.object (.ref (.atom .cells)),.word (.ref .mask),.object (.ref (.atom .query)),
    .word (.ref .hash),.word (.ref .cursor),if b then .object (.ref (bucket q)) else .vacant]

private theorem stored (q : Mode) (x : Input true) :
    (bucket q).value (env q true x)=x.val.resident.record (x.val.contents q) := by
  have h : x.val.hit=some x.val.resident := pick x
  have yes : (x.val.table.search x.val.key).accepts x.val.resident := List.find?_some h
  change _ = Value.record [.word x.val.resident.key.hash,x.val.resident.key.owner,x.val.contents q x.val.resident]
  rw [OwnerKey.Key.same_hash yes]
  cases q with
  | query kind => cases kind <;> rfl
  | remove _ => rfl

private theorem output (q : Mode) (x : Input b) :
    (world q b x).slots (out q b)=Probe.result (x.val.contents q) x.val.table x.val.key := by
  unfold Probe.result MapProbe.Query.result
  change _ = #[_,_,_,_,_,(x.val.hit.map _).map _]
  rw [pick x]
  cases b with
  | false => rfl
  | true =>
    change #[_,_,_,_,_,some (Value.reference ((bucket q).value (env q true x)))] = _
    rw [stored];rfl

private def worker [DecidableEq Instr] (q : Mode) (b : Bool) (p : Checked) : Summarize (world q b) p :=
  fun proc f m => do
    if h : f=args ∧ m=0 then
      let c ← Probe.certify? p proc
      return ⟨b,out q b,m,c.cost,false,fun x => by
        have run_ := c.probe (policy:=x.val.policy) (m:=x.val.mem) x.val.valid x.val.key (x.val.contents q)
        rw [show (x.val.table.search x.val.key).get.isSome=b from x.property] at run_
        have le : x.val.table.work x.val.key ≤ x.val.units q := by
          cases q
          · exact Nat.le_refl _
          · exact Nat.le_max_left ..
        simp only [entry,h.1,h.2,output]
        exact run_.extend (c.cost.mono le),by intro z;contradiction⟩
    none

private theorem hit (x : Input true) : x.val.table.at? x.val.cursor=some x.val.resident :=
  x.val.valid.hit (pick x)
private theorem width (x : Input true) : x.val.done.table.width=x.val.table.width :=
  (WordMap.Remove.corrected x.val.valid.full (hit x)).layout
private def hole (done : Bool) : Structured W V :=
  #[.object (.atom (if done then .repaired else .taken)),.word (.ref .mask),.word (.ref (if done then .hole else .cursor))]
private theorem open_ (q : Mode) (x : Input true) :
    (world q true x).slots (hole false)=Close.args (x.val.contents q) x.val.taken x.val.cursor := by
  unfold Close.args Request.taken
  rw [WordMap.Table.put_width];rfl
private theorem closed (q : Mode) (x : Input true) :
    (world q true x).slots (hole true)=Close.result (x.val.contents q) x.val.done := by
  unfold Close.result Close.args
  rw [width x];rfl

private def close? [DecidableEq Instr] (q : Mode) (b : Bool) (p : Checked) : Summarize (world q b) p :=
  match q,b with
  | .remove pair,true => fun proc f m => do
    if h : f=hole false ∧ m=0 then
      let c ← Close.certify? (K:=OwnerKey.Key) p proc
      return ⟨true,hole true,0,⟨1,20⟩,false,fun x => by
        obtain ⟨_,chain⟩ := WordMap.Remove.start x.val.valid.full (hit x)
        have run_ := c.repairs (read:=x.val.contents (.remove pair)) (policy:=x.val.policy) (m:=x.val.mem) chain
        rw [WordMap.Table.put_width,Nat.add_comm] at run_
        have le : x.val.table.width ≤ x.val.units (.remove pair) := Nat.le_max_right ..
        simp only [entry,h.1,h.2,open_,closed]
        exact run_.extend ((Cost.mk 1 20).mono le),by intro z;contradiction⟩
    none
  | _,_ => fun _ _ _ => none

private theorem take (x : Input true) {f : Structured W V}
    (a : f.object? store=some (.atom .cells)) (j : f.number? i=some (.ref .cursor)) :
    let e := world q true x
    runOp policy (e.slots f) m (.stake store i dst)=
      .ok ⟨true,e.slots ((f.set! store (.object (.atom .taken))).set! dst (.object (bucket q))),m⟩ := by
  have src : liveAt ((world q true x).slots f) store=.ok (x.val.table.storage (x.val.contents q)) :=
    (world q true x).held a
  have pos : readArg ((world q true x).slots f) i=.ok x.val.cursor.toUInt64 := (world q true x).arg j
  have fit := Nat.lt_trans (WordMap.Table.inside (hit x)) x.val.valid.layout.fits
  dsimp only
  rw [WordMap.Table.take src pos fit (hit x),Env.put,Env.put,←stored q x];rfl

private def primitive (q : Mode) (b : Bool) (op : Op) (f : Structured W V) (m : Nat) :
    Option (Adapter.Effect (world q b) op f m) := match op with
  | .stake a i dst =>
    if h : b=true ∧ f.object? a=some (.atom .cells) ∧ f.number? i=some (.ref .cursor) then
      some ⟨true,(f.set! a (.object (.atom .taken))).set! dst (.object (bucket q)),m,
        fun x => by obtain ⟨rfl,cell,idx⟩ := h;exact take x cell idx⟩ else none
  | .drop j =>
    if h : f.object? j=some (.atom .key) ∧ m=0 then
      some ⟨true,f.set! j .vacant,1,fun x => by
        have src : liveAt ((world q b x).slots f) j=.ok x.val.resident.key.owner := (world q b x).held h.1
        simp only [runOp,src,Env.put,h.2,bind,Except.bind,pure,Except.pure];rfl⟩
    else structured? (env q b) (.drop j) f m
  | op => structured? (env q b) op f m

private def pat (q : Mode) (b : Bool) : Pattern W Part :=
  match q with
  | .query kind => MapProbe.Borrow.pattern kind b (map false) (.atom .query) (.atom .key) (value q)
  | .remove pair =>
    let args := fun done =>
      let query := Symbol.object (.ref (.atom .query))
      let item := if done then .object (.atom .key) else .vacant
      let value := if done then (value q).symbol else .vacant
      if pair then #[(map done).symbol,query,item,value] else #[(map done).symbol,query,value]
    ⟨args false,b,args b,if b && !pair then 1 else 0⟩
private theorem frame_ (done : Bool) (e : Env W V) :
    (map done).value e=Value.record [if done then e.object .repaired else e.object .cells,.word (e.scalar .mask)] := by
  cases done <;> rfl
private theorem mapped (q : Mode) (x : Input b) :
    (map b).value (env q b x)=(x.val.table.erase x.val.key).owner (x.val.contents q) := by
  have w := (x.val.valid.size x.val.key).1
  unfold WordMap.Table.owner
  rw [w,frame_]
  simp only [Table.erase,show (x.val.table.search x.val.key).get.isSome=b from x.property]
  split <;> rfl
private theorem meaning (q : Mode) (b : Bool) (x : Input b) :
    (pat q b).eval (world q b x)=spec q x.val := by
  simp only [spec,pick x,←mapped q x]
  cases q with
  | query kind => cases kind <;> cases b <;> rfl
  | remove pair => cases pair <;> cases b <;> rfl

def paths [DecidableEq Instr] (q : Mode) (p : Checked) : Cases (spec q) Bool W Part p :=
  ⟨[false,true],by decide,found,world q,pat q,meaning q,fun b =>
    {worker:=fun w f m => worker q b p w f m <|> close? q b p w f m, primitive:=primitive q b}⟩
def certify? [DecidableEq Instr] (q : Mode) (p : Checked) (proc : CheckedProc) := (paths q p).certify? proc
end Vive.Core.Reference.Library.OwnerMap.Borrow
