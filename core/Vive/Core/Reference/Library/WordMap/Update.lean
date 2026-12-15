-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Counter
import Vive.Core.Reference.Library.WordMap.Add
import Vive.Core.Reference.Library.WordMap.Borrow
import Vive.Core.Reference.Library.WordMap.Storage
import Vive.Core.Reference.Library.Collection.Delegate

/-! A resident edit can report the former value to the caller on
    either exit. The probe selects a physical key by content. -/
namespace Vive.Core.Reference.Library.WordMap.Update
open Adapter
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]

structure Input (K : Type) [KeyForm K] [DecidableEq K] [QueryKey K] where
  table : Table K
  invariant : QueryKey.valid table
  query : K
  argument : UInt64
  state : UInt64
  mem : Memory
  policy : RunPolicy

inductive Mode where | advance | replace | request deriving DecidableEq

def read (k : Mode) (e : Pair K) :=
  if k=.advance then Counter.record e.value else .word e.value

namespace Input
variable (x : Input K)
def search : Borrow.Request K := ⟨x.table,x.invariant,wordValue,x.query,x.policy,x.mem⟩
def found := x.search.hit.isSome
def pos := x.table.cursor x.search.key
def change : Counter.Input := ⟨x.search.hit.getD 0,x.state,x.argument,x.mem,x.policy⟩
def before : Pair K := ⟨x.search.key,x.change.before⟩
def after (k : Mode) : Pair K := ⟨x.search.key,if k=.advance then x.change.after else x.argument⟩
def result (k : Mode) := x.table.put x.pos (some (x.after k))
def args (k : Mode) (table : Table K) (hit : Bool) (out : Option Bool) : Slots :=
  let map := some (table.owner (read k))
  let key := KeyForm.stored x.query
  let view := some (Value.reference key)
  let found := out.map fun yes => Value.word (if yes then 1 else 0)
  match k with
  | .advance => #[map,view,word x.state,some (Counter.record (if hit then x.change.before else x.argument)),found]
  | .replace => #[map,view,word (if hit then x.change.before else x.state),some (Counter.record x.argument),found]
  | .request => #[map,some key,word x.argument,found,out.map fun yes=>.word (if yes then x.change.before else 0)]
def spec (k : Mode) : Call :=
  let ok := !x.found || k != .advance || x.change.ok
  let table := if x.found then x.result k else x.table
  ⟨x.args k x.table false none,x.mem,x.policy,x.search.work,ok,
   x.args k table x.found (if ok then some x.found else none),x.mem⟩

theorem hit (found : x.found) : x.table.at? x.pos = some x.before := by
  rw [pos,(QueryKey.full x.invariant).terminal]
  change x.search.hit.map _ = _
  cases h:x.search.hit
  · simp [Input.found,h] at found
  · simp [before,change,h]
theorem updated (k : Mode) (found : x.found) (q : K) :
    (x.result k).get q = if q=x.search.key then some (x.after k).value else x.table.get q :=
  x.search.valid.updated (x:=x.after k) (Or.inl found) q
end Input

private abbrev Arm := Bool × Bool
private def classify (x : Input K) := (x.found,x.change.ok)
private abbrev State (b : Arm) := Sample (classify (K:=K)) b

private inductive Mark where | hash | pos | mask | state | old | argument deriving DecidableEq
private inductive Data where | cells | taken | filled | query | key | before | after | argument deriving DecidableEq
private abbrev Part := Payload Mark Data
private abbrev Frame := Structured Mark Data
private def env (k : Mode) (b : Arm) (s : State (K:=K) b) : Env Mark Data :=
  let x:=s.val
  {scalar
    | .hash => KeyForm.hash x.search.key | .pos => x.pos.toUInt64
    | .mask => mask x.table.width | .state => x.state | .old => x.change.before | .argument => x.argument
   object
    | .cells => x.table.storage (read k)
    | .taken => (x.table.put x.pos none).storage (read k)
    | .filled => (x.result k).storage (read k)
    | .query => KeyForm.stored x.query | .key => KeyForm.stored x.search.key
    | .before => Counter.record x.change.before | .after => Counter.record x.change.after | .argument => Counter.record x.argument
   policy:=x.policy, memory:=fun _=>x.mem, units:=x.search.work}

private abbrev world k b := World.structured (env (K:=K) k b)
private abbrev Slot := Symbol Mark Part
private def atom (d : Data) : Slot := .object (.atom d)
private def reg (w : Mark) : Slot := .word (.ref w)
private def value (k : Mode) (new : Bool) : Part :=
  if k=.advance then .atom (if new then .after else .before)
  else .word (.ref (if new then .argument else .old))
private def bucket (k : Mode) (new : Bool) : Part := .tuple [.word (.ref .hash),.atom .key,value k new]
private def args (k : Mode) (rows : Data) (hit : Bool) (out : Option Bool) : Frame :=
  let map : Slot := .object (.tuple [.atom rows,.word (.ref .mask)])
  let view : Slot := .object (.ref (.atom .query))
  let found := out.elim .vacant fun yes=>Symbol.word (.lit (if yes then 1 else 0))
  match k with
  | .advance => #[map,view,reg .state,atom (if hit then .before else .argument),found]
  | .replace => #[map,view,reg (if hit then .old else .state),.object (.tuple [.word (.ref .argument)]),found]
  | .request => #[map,atom .query,reg .argument,found,out.elim .vacant fun yes=>if yes then reg .old else .word (.lit 0)]
private def pattern (k : Mode) (b : Arm) : Pattern Mark Part :=
  let ok := !b.1 || k != .advance || b.2
  ⟨args k .cells false none,ok,args k (if b.1 then .filled else .cells) b.1 (if ok then some b.1 else none),0⟩

private theorem meaning (k : Mode) (b : Arm) (x : State (K:=K) b) :
    (pattern k b).eval (world k b x)=x.val.spec k := by
  have hit : x.val.found=b.1 := congrArg Prod.fst x.property
  have ok : x.val.change.ok=b.2 := congrArg Prod.snd x.property
  have owner : (x.val.result k).owner (read k)=.record [(x.val.result k).storage (read k),.word (mask x.val.table.width)] := by
    simp [Table.owner,Input.result]
  unfold Input.spec;rw [hit,ok]
  rcases b with ⟨_ | _,_ | _⟩ <;>simp only [Bool.false_eq_true,↓reduceIte,Input.args,owner] <;>cases k <;>rfl

private def probe (k : Mode) : Lookup Mark Data := ⟨.cells,.mask,.atom .query,.atom .key,.hash,.pos,value k false⟩

private theorem describes (k : Mode) (s : State (K:=K) b) : (probe k).Describes (world k b s) b.1 K := by
  have hit : s.val.search.hit.isSome=b.1 := congrArg Prod.fst s.property
  refine ⟨s.val.table,s.val.query,read k,s.val.invariant,Nat.le_refl _,rfl,hit,?_⟩
  unfold QueryKey.result
  change _ = #[_,_,_,_,_,s.val.search.hit.map _]
  have opt : s.val.search.hit=if b.1 then some s.val.change.before else none := by
    unfold Input.change;rw [←hit];cases s.val.search.hit <;>rfl
  rw [opt];rcases b with ⟨_ | _,z⟩ <;>cases k <;>rfl

private def callback (ok : Bool) : Pattern Mark Part :=
  ⟨#[atom .before,.word (.ref .state),atom .argument],ok,#[atom .after,.word (.ref .state),atom .before],0⟩

private def worker [DecidableEq Instr] [QueryKey.Reader K] (p : Checked) (k : Mode) (b : Arm) :
    Summarize (world (K:=K) k b) p := fun q f m =>
  (probe k).worker? p (describes k) q f m <|>
    Collection.Delegate.service 0 (callback b.2) (env:=world (K:=K) k b) (fun s=>s.val.change)
      (fun _=>Nat.zero_le _) (fun s=>by
        have ok : s.val.change.ok=b.2 := congrArg Prod.snd s.property
        unfold Counter.Input.spec;rw [ok];rfl) (Counter.certify? true p) q f m

private def primitive (k : Mode) (b : Arm) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (world (K:=K) k b) op f m) := match op with
  | .stake i ptr d =>
    if h : b.1 ∧ f.object? i=some (.atom .cells) ∧ f.number? ptr=some (.ref .pos) then
      some ⟨true,(f.set! i (atom .taken)).set! d (.object (bucket k false)),m,fun s=>by
        let x:=s.val
        let e:=world k b s
        have found : x.found=b.1 := congrArg Prod.fst s.property
        have cells : liveAt (e.slots f) i=.ok (x.table.storage (read k)) := e.held h.2.1
        have pos : readArg (e.slots f) ptr=.ok x.pos.toUInt64 := e.arg h.2.2
        dsimp only;rw [Table.take cells pos (x.search.valid.cursor_fit _) (x.hit (found.trans h.1)),Env.put,Env.put];cases k <;>rfl⟩
    else none
  | .sput i ptr d =>
    if h : b.1 ∧ f.object? i=some (.atom .taken) ∧ f.number? ptr=some (.ref .pos) ∧ f.object? d=some (bucket k true) then
      some ⟨true,(f.set! d .vacant).set! i (atom .filled),m,fun s=>by
        let x:=s.val
        let e:=world k b s
        have found : x.found=b.1 := congrArg Prod.fst s.property
        have lt := Table.inside (x.hit (found.trans h.1))
        have cells : liveAt (e.slots f) i=.ok ((x.table.put x.pos none).storage (read k)) := e.held h.2.1
        have pos : readArg (e.slots f) ptr=.ok x.pos.toUInt64 := e.arg h.2.2.1
        have item : liveAt (e.slots f) d=.ok ((x.after k).record (read k)) := by cases k <;> exact e.held h.2.2.2
        have write : (x.table.put x.pos none).put x.pos (some (x.after k))=x.result k := by
          simp only [Input.result,Table.put,Array.set!_eq_setIfInBounds,Array.setIfInBounds_setIfInBounds]
        dsimp only
        rw [Table.give cells pos (x.search.valid.cursor_fit _) (by simpa using lt) (Table.put_hit lt) item,
          write,Env.put,Env.put];rfl⟩
    else none
  | op => structured? (env k b) op f m

def paths [DecidableEq Instr] [QueryKey.Reader K] (k : Mode) (p : Checked) :
    Cases (fun x:Input K =>x.spec k) Arm Mark Part p :=
  ⟨[(false,false),(false,true),(true,false),(true,true)],by rintro ⟨_ | _,_ | _⟩ <;>decide,
   classify,world k,pattern k,meaning k,fun b=>{worker:=worker p k b,primitive:=primitive k b}⟩

end Vive.Core.Reference.Library.WordMap.Update
