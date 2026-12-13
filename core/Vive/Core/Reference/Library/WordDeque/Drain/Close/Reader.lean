-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Drain.Close.Scheme
import Vive.Core.Reference.Library.WordDeque.Drain.Close.Tests

/-! Certify the selected finish worker across both wrapped movement
    directions. Every successful move enters a vacant physical slot
    and the result is the checked packed survivor ring. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Drain.Close
open Adapter

private def metrics (t : Route) : Image.Metrics (values (α:=α) (.start t)) false α :=
  ⟨fun x => x.val.d.image,.ref .len,.ref .cap,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
private theorem move (x : Input α (.loop s b)) (f : Frame)
    (h : f.object? i = some (.atom false)) (a : f.number? u = some (.ref .src)) (v : f.number? z = some (.ref .dst)) :
    let e := env (.loop s b) x
    runOp policy (e.slots f) m (.smove i u i z) = .ok ⟨true,e.slots (f.set! i (obj true)),m⟩ := by
  let t := x.val
  let e := env (.loop s b) x
  have slot : Image.Holds (e.slots f) i t.image := .inl (e.held h)
  have src_ : Image.Address (e.slots f) u (t.v.pos t.source) := ⟨_,e.arg a,t.valid.physical_word t.atSource⟩
  have dst_ : Image.Address (e.slots f) z (t.v.pos t.target) := ⟨_,e.arg v,t.valid.physical_word t.atTarget⟩
  obtain ⟨live,vacant,eq⟩ := t.moved
  dsimp only
  rw [slot.move src_ dst_ (t.valid.position t.atSource) (t.valid.position t.atTarget) live vacant,eq,Env.put]; rfl

private def action (k : Phase) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (env (α:=α) k) op f m) :=
  match k,op with
  | .start t,op => (metrics t).effect? op f m
  | .loop ..,.smove i a j b =>
    if h : i=j ∧ f.object? i = some (.atom false) ∧ f.number? a = some (.ref .src) ∧ f.number? b = some (.ref .dst) then
      some ⟨true,f.set! i (obj true),m,fun x => by
        obtain ⟨rfl,slot,src_,dst_⟩ := h; exact move x f slot src_ dst_⟩ else none
  | _,_ => none

private theorem initSrc (x : Before α s true) :
    let e := old s true x
    DequeRead.wrapped (e.scalar .addSrc) (e.scalar .cap) = e.scalar .src :=
  (first_pair x.val (going x).width (going x).yes).1
private theorem initDst (x : Before α s true) :
    let e := old s true x
    DequeRead.wrapped (e.scalar (targetKey s)) (e.scalar .cap) = e.scalar .dst := by
  have h := (first_pair x.val (going x).width (going x).yes).2
  cases s <;> exact h
private def adjust [DecidableEq Instr] (p : Checked) : (k : Phase) → Summarize (env (α:=α) k) p
  | .start (.travel .front _) => Wrap.worker (.ref .sum) (.ref .cap) (.ref .moved) (fun x => adjusted _ x.val.valid)
  | _ => fun _ _ _ => none
private def normalize [DecidableEq Instr] (p : Checked) : (k : Phase) → Summarize (env (α:=α) k) p
  | .start (.travel s true) => fun proc f m =>
    Wrap.worker (env := old s true) (.ref .addSrc) (.ref .cap) (.ref .src) initSrc proc f m <|>
    Wrap.worker (env := old s true) (.ref (targetKey s)) (.ref .cap) (.ref .dst) initDst proc f m
  | .loop s true => fun proc f m =>
    Wrap.worker (env := env (.loop s true)) (.ref .addSrc) (.ref .cap) (.ref .src') (fun x => x.val.from_next (more x.property)) proc f m <|>
    Wrap.worker (env := env (.loop s true)) (.ref .addDst) (.ref .cap) (.ref .dst') (fun x => x.val.to_next (more x.property)) proc f m
  | _ => fun _ _ _ => none
private def paths [DecidableEq Instr] (p : Checked) : Flow.Flexible (scheme (α:=α)) p where
  all := Phase.all
  covers := Phase.covers
  reader k := { compare := compare k, calculate := calculate k
                worker := fun proc f m => adjust p k proc f m <|> normalize p k proc f m
                primitive := fun op f m => action k op f m <|> structured? (values k) op f m }
  sound := sound
abbrev Worker (α : Type) [Resident α] (p : Checked) (proc : CheckedProc) := Implementation (spec (α:=α)) p proc
private def make (h : VacantLocals proc 15) (c : Flow.Proof (scheme (α:=α)).invariant p proc) : Worker α p proc where
  cost := ⟨c.rate,c.rate⟩
  executes x := by
    change Returns p x.policy (c.rate+c.rate*x.d.cost) (Machine.frame proc (params x.d)) x.mem
      (decide (¬x.d.active)) (result x) x.mem
    rw [Machine.frame,entry_vacant_locals h,show c.rate+c.rate*x.d.cost=c.rate*(x.d.cost+1) by rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]]
    exact c.runs ⟨_,begin x⟩
def raw? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) : Option (Worker α p proc) :=
  if h : VacantLocals proc 15 then (Flow.Flexible.certify? (paths p) proc).map (make h) else none

end Drain.Close

end Vive.Core.Reference.Library.WordDeque
