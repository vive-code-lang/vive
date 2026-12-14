-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Load
import Vive.Core.Reference.Library.PackedKey.Starts.Proof
import Vive.Core.Reference.Library.Adapter.Contract
import Vive.Core.Reference.Library.Adapter.Forward

namespace Vive.Core.Reference.Library.PackedKey.Starts
open Adapter

def address : Phase → Option F
  | .test _ => some i
  | .part _ => some count
  | _ => none

private theorem live (r : Given s) (h : address s.out=some u) :
    eval r.val u=r.val.i.toUInt64 ∧ r.val.x.fits ∧ 8*r.val.i<r.val.x.n := by
  let c := r.val
  rw [pick r] at h
  change address (route c)=some u at h
  change eval c u=c.i.toUInt64 ∧ c.x.fits ∧ 8*c.i<c.x.n
  unfold route at h
  by_cases first_ : c.begin_
  · simp [first_,address] at h
  have go : c.begin_=false := by cases v : c.begin_ <;>simp_all
  rw [if_neg first_] at h
  by_cases lt : c.i<c.x.count
  · rw [if_pos lt] at h
    have eq : i=u := Option.some.inj h
    rw [←eq]
    exact ⟨rfl,c.ok go,by unfold Input.count at lt;omega⟩
  rw [if_neg lt] at h
  by_cases z : c.x.rem=0
  · simp [z,address] at h
  rw [if_neg z] at h
  have eq : count=u := Option.some.inj h
  have last : c.i=c.x.count := by have:=c.bound;omega
  rw [←eq,groups,last]
  exact ⟨rfl,c.ok go,by unfold Input.count;unfold Input.rem at z;omega⟩

private def packet (k : Bool) : Slot := .word (.ref (.var (.packet k)))
private theorem load (r : Given s) {f : Template F Part}
    (source : f.object? src=some (.ref (.atom k))) (arg_ : f.number? arg=some (.ref u))
    (at_ : address s.out=some u) :
    runOp policy ((world s r).slots f) mem (.load dst src arg)=
      .ok ⟨true,(world s r).slots (f.set! dst (packet k)),mem⟩ := by
  obtain ⟨addr,ok,lt⟩ := live r at_
  let cell := (r.val.x.atKey k).data
  have inside : r.val.i<cell.cells.size := by
    obtain ⟨a_,b_⟩ := r.val.x.valid ok lt
    cases k <;> assumption
  exact loadPacket (world s r) cell source rfl arg_ addr inside rfl

private def reader (p : Checked) (s : tree.Leaf) : Reader (world s) p :=
  {Formula.reader p env tree s with primitive:=fun op f m => match op with
    | .load j d arg =>
      match src : f.object? d,at_ : address s.out with
      | some (.ref (.atom k)),some u =>
        if eq : f.number? arg=some (.ref u) then
          some ⟨true,f.set! j (packet k),m,fun r => load r src eq at_⟩
        else none
      | _,_ => none
    | other => structured? (fun (r : Given s) => symbols r.val) other f m}
def paths (p : Checked) : Flow.Flexible scheme p where
  all := tree.leaves.attach
  covers := by intro k;simp
  reader := reader p
  sound := sound

private def worker (h : VacantLocals q 20) (c : Flow.Proof scheme.invariant p q) :
    Implementation Input.spec p q where
  cost := ⟨c.rate*2,c.rate⟩
  executes x := by
    have run := c.runs (node (first x))
    unfold Flow.Invariant.run at run
    rw [state] at run
    change Returns p x.policy (c.rate*2+c.rate*x.count) (Machine.frame q (x.args none))
      x.mem true (x.args (word x.reply)) x.mem
    rw [Machine.frame,entry_vacant_locals h,show c.rate*2+c.rate*x.count=c.rate*(x.count+2) by rw [Nat.mul_add,Nat.add_comm]]
    exact run

def certify? (p : Checked) (q : CheckedProc) :=
  if h : VacantLocals q 20 then ((paths p).certify? q).map (worker h) else none
def rule := Raw.rule "Vive.Core.Reference.Library.PackedKey.Starts.Input.spec"
  "Two packed keys with exactly ceil(byte count / 8) words each"
  "Returns one exactly when the second key is a byte prefix of the first, ignoring padding"
  "Never refuses" "Preserves both keys and memory"
  "number of complete eight-byte packets in the second key" Input.spec (Forward.read? 3 (fun _ => ⟨rfl,rfl⟩) certify?)
end Vive.Core.Reference.Library.PackedKey.Starts
