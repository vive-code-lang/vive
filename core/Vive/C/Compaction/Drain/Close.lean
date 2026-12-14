-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Drain.Endpoints
import Vive.C.Compaction.Drain.Finish

/-! Each successful pop passes its item to the destructor at L1.
A complete close returns the original backing with its surviving
length and the chronological sequence of helper invocations. -/
namespace Vive.C.Compaction.Drain
open Into (dst)
variable {s : State α} {c : Cursor α} {w : Worker} {lookup : Lookup} {drop : Option String}

def destruction (drop : Option String) (x : α) := drop.toList.map (fun f => Effect.destroy f x)
def destroyed (drop : Option String) (xs : List α) := xs.flatMap (destruction drop)

def Publishes (w : Worker) (lookup : Lookup) (pc : String) (s : State α)
    (b : Buffer α) (cost : Nat) (xs : List (Effect α)) :=
  ∃ post, w.Completes lookup pc s ⟨true,post,cost,xs⟩ ∧ post dst = some (.buffer b)

private theorem stop (f : Closes lookup w t drop) (live : s resident = some (.cursor c))
    (model : c.Models cap logical) (all : c.read = c.storage.len) :
    Publishes w lookup "L3" s c.finish 7 [] := by
  let args := drainArgs dst
  have arg : send s args resident = some (.cursor c) := (sent s).trans live
  obtain ⟨post,ran,b⟩ := complete f.finishes arg model all
  let out := receive s post args
  have ret : w.Completes lookup "L4" out ⟨true,out,1,[]⟩ := .ret f.form.fetch
  have site : w.fetch "L3" = some (.apply_ f.finish.worker.name finishArgs "L4" "L5") := f.form.fetch
  exact ⟨out,Worker.Completes.apply_ site f.finish.found f.ended ran ret,(resumedOut _ _ (by decide)).trans b⟩

private def carry := drainArgs s2
private def arg (s : State α) := send s carry

private theorem passCursor (live : s resident = some (.cursor c)) : arg s resident = some (.cursor c) := (sent s).trans live

private theorem call (f : Closes lookup w t drop) (taken : Delivers f.next.worker lookup (arg s) ok c item)
    (rest : ∀ u, u resident = some (.cursor c) → u s2 = item →
      Publishes w lookup (if ok then "L1" else "L3") u b n events) :
    Publishes w lookup "L0" s b (n+5) events := by
  obtain ⟨v,ran,cur,val⟩ := taken
  let u := receive s v carry
  have r : u resident = some (.cursor c) := (resumed _ _).trans cur
  have got : u s2 = item := (resumedOut _ _ (by decide)).trans val
  obtain ⟨post,run_,out⟩ := rest u r got
  have site : w.fetch "L0" = some (.apply_ f.next.worker.name popArgs "L1" "L3") := f.form.fetch
  exact ⟨post,Worker.Completes.apply_ site f.next.found f.taken ran run_,out⟩

private def retired (drop : Option String) (s : State α) : State α :=
  if drop.isSome then (fun p => if p = s2 then none else s p) else s

private theorem emitted (f : Closes lookup w t drop) (item : s s2 = some (.item x)) :
    w.step "L1" s = some (.go "L2" (retired drop s) (destruction drop x)) := by
  have site : w.fetch "L1" = some (destructor drop) := f.form.fetch
  cases drop <;> simp [Worker.step,site,destructor,retired,destruction,Operation.step,item]

private theorem discard (f : Closes lookup w t drop) (cur : s resident = some (.cursor c)) (item : s s2 = some (.item x))
    (tail : ∀ u, u resident = some (.cursor c) → Publishes w lookup "L0" u b n events) :
    Publishes w lookup "L1" s b (n+2) (destruction drop x ++ events) := by
  have keep : retired drop s resident = some (.cursor c) := by
    cases drop <;> simp [retired,show resident ≠ s2 by decide,cur]
  obtain ⟨post,run_,out⟩ := tail _ keep
  exact ⟨post,(run_.jump (pc := "L2") f.form.fetch).before (emitted f item),out⟩

private theorem walk (f : Closes lookup w t drop) (kept : Array α) (holes : Nat) (xs : List α)
    (model : c.Models cap ⟨kept,holes,xs⟩) (live : s resident = some (.cursor c)) :
    Publishes w lookup "L0" s c.finish (12+7*xs.length) (destroyed drop xs) := by
  induction xs generalizing s c holes with
  | nil =>
    have eq : c.read = c.storage.len := by simpa using model.len_eq.symm
    exact call f (exhausted f.takes (passCursor live) eq) (n := 7) (fun _ r _ => stop f r model eq)
  | cons x xs ih =>
    obtain ⟨valid,cell,next⟩ := model.next (Core.Compaction.next_cons kept holes x xs)
    have taken := delivers (lookup:=lookup) f.takes (passCursor live) valid model.room cell
    rw [show 12+7*(x::xs).length = 12+7*xs.length+2+5 by simp only [List.length_cons]; omega]
    change Publishes _ _ _ _ _ _ (destruction drop x ++ destroyed drop xs)
    exact call f taken (fun _ r item => discard f r item (fun _ u => ih (c := c.advance) (holes+1) next u))

theorem Closes.complete (f : Closes lookup w t drop) (model : c.Models cap logical) (live : s resident = some (.cursor c)) :
    Publishes w lookup w.entry s c.finish (12+7*logical.unread.length) (destroyed drop logical.unread) := by
  obtain ⟨kept,holes,xs,rfl⟩ := logical.as_mk
  rw [f.form.entry,Core.Compaction.unread_mk]
  exact walk f kept holes xs model live

theorem destroyed_named (xs : List α) : destroyed (some name) xs = xs.map (Effect.destroy name) := by
  induction xs <;> simp_all [destroyed,destruction]

theorem destroyed_inert (xs : List α) : destroyed none xs = [] := by
  induction xs <;> simp_all [destroyed,destruction]

theorem Discards.complete (f : Discards lookup w t drop buffer)
    (model : c.Models cap logical) (live : s resident = some (.cursor c)) :
    ∃ post, w.Completes lookup w.entry s ⟨true,post,15+7*logical.unread.length,
      destroyed drop logical.unread ++ [.destroyBuffer buffer c.finish]⟩ := by
  let args := drainArgs s1
  have arg : send s args resident = some (.cursor c) := (sent s).trans live
  obtain ⟨mid,ran,got⟩ := f.close.complete model arg
  let u := receive s mid args
  let post := fun p => if p = s1 then none else u p
  have held : u s1 = some (.buffer c.finish) := (resumedOut _ _ (by decide)).trans got
  have atDrop : w.fetch "L1" = some (.test (.destroy buffer s1) "L2" "L2") := f.form.fetch
  have cleared : w.step "L1" u = some (.go "L2" post [.destroyBuffer buffer c.finish]) := by
    simp [Worker.step,atDrop,Operation.step,held,post]
  have back : w.Completes lookup "L2" post ⟨true,post,1,[]⟩ := .ret f.form.fetch
  have params : routes s closeArgs f.child.worker.params = some args := by rw [f.close.form.params]; rfl
  have call : w.fetch "L0" = some (.apply_ f.child.worker.name closeArgs "L1" "L0") := f.form.fetch
  refine ⟨post,?_⟩
  rw [f.form.entry,show 15+7*logical.unread.length = 2+(12+7*logical.unread.length+1) by omega]
  exact Worker.Completes.apply_ call f.child.found params ran (back.before cleared)

end Vive.C.Compaction.Drain
