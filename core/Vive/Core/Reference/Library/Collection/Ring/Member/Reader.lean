-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Structure
import Vive.Core.Reference.Library.Adapter.Projection
import Vive.Core.Reference.Library.Collection.Ring.Open
import Vive.Core.Reference.Library.Collection.Ring.Member.Scan

/-! Compose the selected run splitter and scans along all caller paths. -/
namespace Vive.Core.Reference.Library.Collection.Ring.Member
open Adapter
variable {k : Keys α}
abbrev Flags := Bool × Bool
def flags (r : Input k) : Flags := (r.search 0 r.ring.first,r.search r.ring.first r.ring.second)
private theorem found (r : Input k) :
    r.search 0 r.ring.len = ((flags r).1 || (flags r).2) := by
  have e := r.split r.ring.first r.ring.second 0
  have sum : r.ring.first+r.ring.second = r.ring.len := by unfold Data.second Data.first;omega
  simpa only [sum,Nat.zero_add,flags] using e
inductive Mark where | head | first | second deriving DecidableEq
private abbrev Slot := Symbol Mark (Payload Mark Bool)
private abbrev Frame := Array Slot
private abbrev Sample_ (k : Keys α) (b : Flags) := Sample (flags (k:=k)) b
private def values (x : Sample_ k b) : Env Mark Bool :=
  let r := x.val
  { scalar i := match i with
      | .head => r.ring.head.toUInt64
      | .first => r.ring.first.toUInt64
      | .second => r.ring.second.toUInt64
    object key := if key then k.value r.needle else r.ring.storage
    memory _ := r.mem, policy := r.policy, units := r.work }
private def env (x : Sample_ k b) := (values x).structured
private def root : Slot := .object (.ref (.tuple [.atom false,.word (.ref .head)]))
private def loan (key : Bool) : Slot := .object (.ref (.atom key))
private def part (second : Bool) : Slot := .object (.tuple (if second then
  [.word (.lit 0),.word (.ref .second)] else [.word (.ref .head),.word (.ref .first)]))
private def answer (yes : Bool) : Slot := .word (.lit (bit yes))
private def scan (second : Bool) (out : Slot) : Frame :=
  #[loan false,loan true,if second then .word (.lit 0) else .word (.ref .head),
    .word (.ref (if second then .second else .first)),out]
private def splitIn : Frame := #[root,.vacant,.vacant]
private def splitOut : Frame := #[root,part false,part true]
private def args (out : Slot) : Frame := #[root,loan true,out]

private def pieces (k : Keys α) (b : Flags) (c : Implementation Request.shared p proc) :
    Summary (env (k:=k) (b:=b)) p (entry env proc splitIn) 0 :=
  ⟨true,splitOut,0,c.cost,false,fun x =>
    (c.executes x.val.toRequest).extend (c.cost.mono (Nat.zero_le x.val.work)),by intro h;contradiction⟩

private def region (r : Input k) (second : Bool) :=
  if second then r.toRequest.back else r.toRequest.front
private def flag (b : Flags) (second : Bool) := if second then b.2 else b.1
private theorem verdict (x : Sample_ k b) (second : Bool) :
    x.val.search (region x.val second).offset (region x.val second).size = flag b second := by
  have h := congrArg (fun b => flag b second) x.property
  cases second <;> exact h
private def test (g : Scan.Graph k p q) (b : Flags) (second : Bool) :
    Summary (env (k:=k) (b:=b)) p (entry env q (scan second .vacant)) 0 :=
  ⟨true,scan second (answer (flag b second)),0,Scan.cost,false,fun x => by
    let v := region x.val second
    have width : v.size ≤ x.val.ring.len := by have := v.logical;omega
    have enough := Scan.cost.mono (Nat.mul_le_mul_right (1+k.size x.val.needle) width)
    have run := (Scan.executes g x.val v).extend enough
    change Returns p _ _ (Machine.frame q (Scan.args x.val v none)) _ true
      (Scan.args x.val v (word (bit (x.val.search v.offset v.size)))) _ at run
    rw [show x.val.search v.offset v.size = _ from verdict x second] at run
    cases second <;> exact run,by intro h;contradiction⟩

def paths [DecidableEq Instr] (p : Checked) (eq? : ∀ p q, Option (PLift (Evaluates k p q))) :
    Cases (Input.spec (k:=k)) Flags Mark (Payload Mark Bool) p where
  all := [(false,false),(false,true),(true,false),(true,true)]
  covers := by rintro ⟨a,b⟩; cases a <;> cases b <;> decide
  classify := flags
  world _ := env
  pattern b := ⟨args .vacant,true,args (answer (b.1 || b.2)),0⟩
  meaning b x := by simp only [Input.spec,found,x.property];rfl
  reader b := { primitive := structured? values, worker := fun q f m => do
    if h : f = splitIn ∧ m=0 then
      return h.1 ▸ h.2 ▸ pieces k b (←shared? p q)
    for second in [false,true] do
      if h : f = scan second .vacant ∧ m=0 then
        return h.1 ▸ h.2 ▸ test (←Scan.inspect eq? p q) b second
    none }

private def copied : Layout := {
  input := [.input 0,(Layout.Place.input 1).referent,.vacant], status := .original
  success := [.output 0,(Layout.Place.output 1).referent,.output 2], refusal := [] }

private def contract [DecidableEq Instr] (k : Keys α)
    (eq? : ∀ p q, Option (PLift (Evaluates k p q))) (input success units : String) (byValue := false) : Raw.Contract :=
  let text : Raw.Meaning := ⟨"Vive.Core.Reference.Library.Collection.Ring.Member.Input.spec",
    input,success,"Always succeeds","Retains the ring and key and preserves Reference memory",units⟩
  if byValue then Raw.project text copied Input.spec (fun p => paths p eq?)
  else ⟨text,_,Input.spec (k:=k),fun p q => (paths p eq?).certify? q⟩

def select [DecidableEq Instr] (caller : Proc) : Raw.Registry
  | "deque_contains",[.word] => some (contract words word?
      "A valid ring of words with capacity at most 2^63"
      "Returns 1 exactly when a logical resident equals the query word, and 0 otherwise"
      "live length" (caller.args[1]?.any (fun x => x.ty == .word)))
  | "deque_contains",[.owner] => some (contract owners owner?
      "A valid ring of owned word arrays with capacity at most 2^63 and representable owner lengths"
      "Returns 1 exactly when a logical resident has the same words as the query, regardless of identity. Returns 0 otherwise"
      "live length × (1 + query length)")
  | _,_ => none
end Vive.Core.Reference.Library.Collection.Ring.Member
