-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Birth.Workers
import Vive.Core.Reference.BankLifetime.Birth.Edits

namespace Vive.Core.Reference.BankLifetime
namespace Birth

open Scheduler (Task Activation Saved World)
open Machine (Continuation)
open Table (pair Flow)
variable {p : Checked} {a b : Activation} {t : Task}

theorem Body.within {pc : Nat} (ok : Body p q) (site : q.code[pc]? = some (.step op y n)) : Linked.Edges q y n := by
  simpa [Linked.Edges,Interleaving.Schedule.bounds] using ok.bounds site

def callers (p : Checked) : List Continuation → List Saved → Table
  | k :: ks, s :: ss => pair (frame k.caller.slots s.banks (pending p k.caller.proc k.caller.pc) k.args) (callers p ks ss)
  | _,_ => Table.empty

def current (p : Checked) (a : Activation) (skip : List Nat := []) : Table :=
  pair (frame a.frame.slots a.banks (pending p a.frame.proc a.frame.pc) skip) (callers p a.stack a.saved)

def tracked (p : Checked) : Task → Table
  | .active a => current p a
  | .returned (.returned _ slots) _ banks => frame slots banks []
  | .returned (.fault _) .. => Table.empty
  | .joining a site _ l r => pair (tracked p l) (pair (tracked p r) (current p a (site.left.slots ++ site.right.slots)))

private theorem callers_same : Same (callers p ks ss) (savedBanks ks ss) := by
  induction ks generalizing ss <;> cases ss <;> first | exact .refl | exact (Same.frame _ _ _ _).join (by apply_assumption)

private theorem current_same : Same (current p a skip) (BankLifetime.current a skip) :=
  (Same.frame _ _ _ _).join callers_same

/-- Erase unobservable empty positions and mark pending introductions.
    Both tables resolve exactly the same keys to the same live cells. -/
theorem agrees (p : Checked) (t : Task) : Same (tracked p t) (positions t) := by
  induction t with
  | active a => exact current_same
  | returned result _ _ => cases result <;> first | exact .refl | exact Same.frame _ _ _ _
  | joining _ _ _ _ _ left right => exact left.join (right.join current_same)

abbrev Path (p : Checked) (t : Task) (w : World) (u : Task) (z : World) :=
  Flow (tracked p t) w.nextBank (tracked p u) z.nextBank

inductive Stack (p : Checked) (base : Nat) : Nat → List Continuation → List Saved → Prop
  | root (room : base ≤ need) : Stack p base need [] []
  | saved {k : Continuation} {s : Saved} (proc : Body p k.caller.proc)
      (size : s.banks.size = k.caller.proc.decl.slots.length)
      (site : ∃ name ts ws, k.caller.proc.code[k.caller.pc]? = some (.step (.call name ts k.args ws) k.yes k.no))
      (match_ : s.actuals = k.args) (enough : k.args.length ≤ need) (rest : Stack p base s.banks.size ks ss) :
      Stack p base need (k::ks) (s::ss)

structure Active (p : Checked) (base : Nat) (a : Activation) : Prop where
  code : Body p a.frame.proc
  size : a.banks.size = a.frame.proc.decl.slots.length
  pc : a.frame.pc < a.frame.proc.code.size
  stack : Stack p base a.banks.size a.stack a.saved

inductive Tree (p : Checked) : Nat → Task → Prop
  | live (body : Active p need v) : Tree p need (.active v)
  | returned {banks : Array System.Row} (room : need ≤ banks.size) : Tree p need (.returned (.returned ok slots) held banks)
  | fault : Tree p need (.returned (.fault msg) held banks)
  | fork {site : Parallel.Site} (body : Active p need v) (resume : ∀ l r, site.continuation l r < v.frame.proc.code.size)
      (reserved : Worker p v.frame.proc v.frame.pc site)
      (left : Tree p site.left.slots.length l) (right : Tree p site.right.slots.length r) :
      Tree p need (.joining v site cut l r)

theorem Active.here (h : Active p need a) (proc : b.frame.proc = a.frame.proc) (pc : b.frame.pc < a.frame.proc.code.size)
    (size : b.banks.size = a.banks.size) (stack : b.stack = a.stack) (saved : b.saved = a.saved) :
    Active p need b :=
  ⟨by rw [proc]; exact h.code,by rw [proc,size]; exact h.size,by rwa [proc],by rw [size,stack,saved]; exact h.stack⟩

theorem Active.raw (h : Active p need a) (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (ran : Advanced p a w y n t z) : Tree p need t ∧ Path p (.active a) w t z := by
  cases ran with
  | wait => exact ⟨.live h,.same _ _⟩
  | next tag size cursor flow =>
    refine ⟨.live (h.here rfl ((h.code.within site).within tag) size rfl rfl),?_⟩
    unfold Path
    rw [cursor]
    exact flow.left _

end Birth

end Vive.Core.Reference.BankLifetime
