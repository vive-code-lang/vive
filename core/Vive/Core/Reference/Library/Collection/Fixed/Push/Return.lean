-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Fixed.Push.Model
import Vive.Core.Reference.Library.Collection.Dense.Append.Worker

/-! Once the selected append returns, a rejected donor is
    repacked as the same fixed row. Success retires its empty
    storage and increments the explicit row count. -/
namespace Vive.Core.Reference.Library.Collection

namespace Fixed

namespace Push
open Dense (Buffer owned)
def code (append : String) : List Instr :=
  [.step (.unpack 0 [3,4,5]) 1 1,
   .step (.cmp .lt (.reg 5) (.lit 18446744073709551615)) 2 13,
   .step (.unpack 1 [2]) 3 3,
   .step (.capacity 6 3) 4 4,
   .step (.cmp .eq (.reg 6) (.lit 0)) 5 7,
   .step (.len 7 2) 6 6,
   .step (.reserve 3 (.reg 7)) 7 12,
   .step (.call append [] [3,2] []) 8 12,
   .step (.releaseEmpty 2) 9 8,
   .step (.bin .add 5 (.reg 5) (.lit 1)) 10 10,
   .step (.pack 0 [3,4,5]) 11 11,
   .ret true,
   .step (.pack 1 [2]) 13 13,
   .step (.pack 0 [3,4,5]) 14 14,
   .ret false]
structure Kernel (p : Checked) (q : CheckedProc) where
  child : Worker p (Adapter.Implementation Dense.Append.spec p)
  body : Body q (code child.name) 6
def inspect? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Kernel p q) := do
  let child ← Worker.find? p q 7 (Dense.Append.read? p)
  let body ← body? q (code child.name) 6
  return ⟨child,body.down⟩
structure Scratch where
  capacity : Option Value := none
  length : Option Value := none
def restored (r : Request) (t : Scratch) :=
  #[some r.table.value,some (array r.row),none,none,none,none,t.capacity,t.length]
def committed (r : Request) (t : Scratch) :=
  #[some r.advanced.value,none,none,none,none,none,t.capacity,t.length]
def state (r : Request) (t : Scratch) (row_ data : Option Value) (dst : Buffer) (count : UInt64) :=
  #[none,row_,data,owned dst,some (width r.table.width),word count,t.capacity,t.length]
def pending (r : Request) (t : Scratch) := state r t (some (array r.row)) none r.table.cells r.table.count
def unwrapped (r : Request) (t : Scratch) (dst src : Buffer) := state r t none (owned src) dst r.table.count
def open_ (r : Request) (t : Scratch) := unwrapped r t r.table.cells r.row
def acquired (r : Request) (t : Scratch) := unwrapped r t r.dst r.row
def called (r : Request) (t : Scratch) := unwrapped r t r.stage.dst r.stage.src
def advanced (r : Request) (t : Scratch) (n : UInt64) := state r t none none r.stage.dst n

variable (g : Kernel p q) (r : Request) (t : Scratch)
include g in
theorem retained : Returns p r.policy (n+2) ⟨q,13,pending r t⟩ m false r.args m := by
  have keep : runOp r.policy (pending r t) m (.pack 0 [3,4,5])=.ok ⟨true,restored r t,m⟩ := rfl
  exact ⟨restored r t,(step (g.body.site 13) keep).trans (ret (g.body.site 14)),rfl⟩
include g in
theorem refuse_ : Returns p r.policy (n+3) ⟨q,12,open_ r t⟩ m false r.args m := by
  have keep : runOp r.policy (open_ r t) m (.pack 1 [2])=.ok ⟨true,pending r t,m⟩ := rfl
  exact (retained (n:=n) g r t).before (step (g.body.site 12) keep)

private theorem settle (h : r.stage.ok) :
    runOp r.policy (called r t) r.stage.mem (.releaseEmpty 2)=.ok ⟨true,advanced r t r.table.count,r.released⟩ := by
  obtain ⟨_,nil_,cap⟩ := Dense.Append.accepted r.join h
  have row_ : r.stage.src=⟨r.row.cap,#[]⟩ := by
    change r.stage.src.cap=r.row.cap at cap
    change r.stage.src.items=#[] at nil_
    rw [←cap,←nil_]
  rw [called,row_]; rfl
include g in
private theorem publish (h : r.stage.ok) :
    Returns p r.policy 4 ⟨q,8,called r t⟩ r.stage.mem true #[some r.advanced.value,none] r.released := by
  have add : runOp r.policy (advanced r t r.table.count) r.released (.bin .add 5 (.reg 5) (.lit 1)) =
      .ok ⟨true,advanced r t r.advanced.count,r.released⟩ := rfl
  have put : runOp r.policy (advanced r t r.advanced.count) r.released (.pack 0 [3,4,5]) =
      .ok ⟨true,committed r t,r.released⟩ := rfl
  exact ⟨committed r t,(step (g.body.site 8) (settle r t h)).trans
    ((step (g.body.site 9) add).trans ((step (g.body.site 10) put).trans (ret (g.body.site 11)))),rfl⟩

include g in
private theorem returned (space : r.space) (ready : r.initial.ok) :
    Returns p r.policy 4 ⟨q,if r.stage.ok then 8 else 12,called r t⟩ r.stage.mem r.ok r.out r.after := by
  simp only [Request.out,Request.ok,Request.after,space,ready,decide_true,Bool.true_and,↓reduceIte]
  cases e : r.stage.ok
  · obtain ⟨dest,src,_⟩ := r.rollback ready e
    rw [called,dest,src]
    exact refuse_ (n:=1) g r t
  · exact publish g r t e
private theorem send (x y : Buffer) :
    ([3,2].map (fun i => (unwrapped r t x y)[i]!)).toArray = Dense.Append.fields x y := rfl
private theorem receive (x y u v : Buffer) :
    restoreArgs (moveArgs (unwrapped r t x y) [3,2]) [3,2] (Dense.Append.fields u v)=
      unwrapped r t u v := rfl

def Kernel.budget (g : Kernel p q) (r : Request) := g.child.cert.cost.bound r.row.len
include g in
theorem runJoin (enough : r.space) (paid : r.initial.ok) :
    Returns p r.policy (g.budget r+5) ⟨q,7,acquired r t⟩ r.initial.mem r.ok r.out r.after := by
  have run_ : Returns p r.policy (g.budget r) (Machine.frame g.child.proc (Dense.Append.fields r.dst r.row))
      r.initial.mem r.stage.ok (Dense.Append.fields r.stage.dst r.stage.src) r.stage.mem := g.child.cert.executes r.join
  exact g.child.call (s:=acquired r t) (ready:=called r t) (g.body.site 7) (send r t r.dst r.row) run_
    (Nat.le_refl 2) (receive r t r.dst r.row _ _) (returned g r t enough paid)
end Push
end Fixed

end Vive.Core.Reference.Library.Collection
