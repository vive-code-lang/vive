-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapInto.Dispose

/-! Check the selected transfer, both ordered drops and the final
    backing operation on the two paths through a consuming loop. -/
namespace Vive.Core.Reference.Library.MapInto.Close
open Adapter
variable {p : Checked} {q : CheckedProc}
private def args : Frame := #[.object .before,.vacant,.vacant]
private def out : Frame := #[.object .after,.object .key,.object .value]
private def yield (k : Mode) (b : Bool) (c : Implementation (spec k.next) p q) :
    Summary (world k b) p (entry (world k b) q args) 0 :=
  ⟨b,if b then out else args,0,c.cost,false,fun x => by
    have ran := c.executes x.val
    have h : x.val.hit.isSome=b := x.property
    cases b
    · have miss : x.val.hit=none := by cases e:x.val.hit <;> simp_all
      have stay : x.val.after=x.val := by simp [Cursor.after,miss]
      cases k <;> simp only [Mode.next,MapInto.spec,transfer,miss,stay] at ran <;> exact ran
    · have hit : x.val.hit=some x.val.pair := by cases e:x.val.hit <;> simp_all [Cursor.pair]
      cases k <;> simp only [Mode.next,MapInto.spec,transfer,hit] at ran <;> exact ran,by intro h;contradiction⟩

private def Mode.finish : Mode → Query | .discardIter => .empty | _ => .finish
private def last : Mode → Frame | .discardIter => #[.object .before] | _ => #[.object .before,.vacant]
private def settle (k : Mode) (c : Implementation (spec k.finish) p q) :
    Summary (world k false) p (entry (world k false) q (last k)) 0 :=
  let recovers := k != .discardIter
  ⟨true,if recovers then #[.vacant,.object .map] else #[.vacant],if recovers then 0 else 3,
    c.cost,false,fun x => by
      have ran := c.executes x.val
      have h : x.val.hit.isSome=false := x.property
      cases k <;> simp only [Mode.finish,MapInto.spec,h] at ran <;> exact ran,by intro h;contradiction⟩
private def calls [DecidableEq Instr] (k : Mode) (b : Bool) (p : Checked) : Summarize (world k b) p :=
  fun proc f m => do
  if h : f=args ∧ m=0 then
    let c ← MapInto.certify? k.next p proc
    return h.1 ▸ h.2 ▸ yield k b c
  if h : b=false ∧ f=last k ∧ m=0 then
    let c ← MapInto.certify? k.finish p proc
    return h.1 ▸ h.2.1 ▸ h.2.2 ▸ settle k c
  none

private def drop (k : Mode) (b : Bool) (f : Frame) (m i) :
    Option (Adapter.Effect (world k b) (.drop i) f m) :=
  if h : f.object? i=some .key ∧ m=0 then
    some ⟨true,f.set! i .vacant,1,fun x => by
      have src : liveAt ((world k b x).slots f) i=.ok x.val.pair.key := (world k b x).held h.1
      simp only [runOp,src,Env.put,h.2,bind,Except.bind,pure,Except.pure];rfl⟩
  else if h : f.object? i=some .value ∧ m=1 then
    some ⟨true,f.set! i .vacant,2,fun x => by
      have src : liveAt ((world k b x).slots f) i=.ok x.val.pair.value := (world k b x).held h.1
      simp only [runOp,src,Env.put,h.2,bind,Except.bind,pure,Except.pure];rfl⟩
  else if h : f.object? i=some .map ∧ m=0 ∧ b=false then
    some ⟨true,f.set! i .vacant,3,fun x => by
      have src : liveAt ((world k b x).slots f) i=.ok x.val.recovered := (world k b x).held h.1
      have e := (x.val.done (x.property.trans h.2.2)).2
      simp only [runOp,src,Env.put,h.2.1,e,Cursor.release_blank,bind,Except.bind,pure,Except.pure];rfl⟩
  else none

private def reader [DecidableEq Instr] (k : Mode) (p : Checked) (b : Bool) : Reader (world k b) p where
  worker := calls k b p
  primitive op f m := match op with | .drop i => drop k b f m i | _ => none

private def checker [DecidableEq Instr] (k : Mode) (p : Checked) : Flow.Check (scheme k) p :=
  ⟨[false,true],by decide,reader k p,sound k⟩
private def run (v : VacantLocals q k.locals) (c : Flow.Proof (scheme k).invariant p q) :
    Implementation k.spec p q where
  cost := ⟨c.rate,c.rate⟩
  executes x := by
    change Returns p x.policy (c.rate+c.rate*x.remaining) (Machine.frame q (k.args x))
      x.mem true (k.out x.t.width) (k.final x.t.width x.disposed)
    rw [Machine.frame,entry_vacant_locals v,Nat.add_comm,←Nat.mul_succ]
    have proof := c.runs (node x)
    cases k <;> exact proof

private def loop? [DecidableEq Instr] (k : Mode) (p : Checked) (q : CheckedProc) : Option (Implementation k.spec p q) := do
  if vac : VacantLocals q k.locals then
    let c ← (checker k p).certify? q
    return run vac c
  none

private def context (k : Mode) (x : Cursor) : Env Unit Bool where
  scalar _ := 0
  object output := if output then blank x.t.width else k.held x
  policy := x.policy
  memory i := if i=0 then x.mem else k.final x.t.width x.disposed
  units := x.remaining
private def input (k : Mode) : Template Unit Bool :=
  if k=.recover then #[.object false,.vacant] else #[.object false]
private def output (k : Mode) : Template Unit Bool :=
  if k=.recover then #[.vacant,.object true] else #[.vacant]
private def summary (k : Mode) (c : Implementation k.spec p q) :
    Summary (context k) p (entry (context k) q (input k)) 0 :=
  ⟨true,output k,1,c.cost,false,fun x => by cases k <;> exact c.executes x,by intro h;contradiction⟩
private def worker [DecidableEq Instr] (k) (p : Checked) : Summarize (context k) p := fun q f m => do
  if h : f=input k ∧ m=0 then
    let c ← loop? k p q
    return h.1 ▸ h.2 ▸ summary k c
  none
def certify? [DecidableEq Instr] (k : Mode) (p : Checked) (q : CheckedProc) : Option (Implementation k.spec p q) := do
  let check : Reader (context k) p := {worker:=worker k p}
  let c ← check.check q (input k) (output k) true (final:=1)
  return ⟨c.cost,fun x => by cases k <;> exact c.executes x⟩

end Vive.Core.Reference.Library.MapInto.Close
