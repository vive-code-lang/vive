-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Authority.Control
import Vive.Core.Typing.Authority

/-! A library can insist on a transition before a partition can be
    rejoined. If it accepts recombining the two *unchanged* states, the
    caller should recover the original grant context. This law composes
    through the same grouping as the scheduler’s standard libraries. -/
namespace Vive.Core.Reference.Interleaving.Authority

open Scheduler (Activation Task World)
open Standard (Ctx Territory Local)

/-- All successful round trips with unchanged grants return the original
    context. The premise allows a library to refuse an early join. -/
def Reversible (r : Language.Rules T A C) : Prop :=
  ∀ {k t a b u}, r.split k t = some (a,b) → r.join k a b = some u → u = t

theorem Reversible.link (a : Reversible left) (b : Reversible right) : Reversible (Link.rules left right) := by
  intro k t x y u parts joined
  obtain ⟨⟨l,r⟩,ls,rest⟩ := Option.bind_eq_some.mp parts
  obtain ⟨⟨l',r'⟩,rs,done_⟩ := Option.bind_eq_some.mp rest
  cases done_
  obtain ⟨f,lf,rest⟩ := Option.bind_eq_some.mp joined
  obtain ⟨g,rg,done_⟩ := Option.bind_eq_some.mp rest
  cases done_
  exact Prod.ext (a ls lf) (b rs rg)

theorem Reversible.frame (a : Reversible r) : Reversible (Vive.Frame.rules r) := by
  intro k t x y u parts joined
  cases k with
  | left | right => cases parts; cases joined; rfl
  | inner k =>
    cases t with
    | none => cases parts; cases joined; rfl
    | some t =>
      obtain ⟨⟨l,r⟩,split,eq⟩ := Option.map_eq_some'.mp parts
      cases eq
      obtain ⟨z,join,eq⟩ := Option.map_eq_some'.mp joined
      cases eq
      exact congrArg some (a split join)

private theorem system : Reversible System.rules := by
  intro k t x y u parts joined
  simp only [System.rules,System.divide] at parts
  split at parts <;> cases parts
  cases joined
  exact List.take_append_drop k t

private theorem channel : Reversible (Channel.rules .word) := by
  rintro ⟨a,b⟩ ⟨tx,rx⟩ x y u parts joined
  cases parts
  cases joined
  cases a <;> cases b <;> simp [Channel.Rights.left,Channel.Rights.right,Channel.Rights.union]

private theorem publication : Reversible AtomicLibrary.rules := by
  intro k t x y u parts joined
  simp only [AtomicLibrary.rules] at parts
  split at parts <;> cases parts
  cases joined

private theorem transaction : Reversible ProtocolLibrary.rules := by
  intro k t x y u parts joined
  cases parts
  cases joined
  rfl

theorem reversible : Reversible Standard.rules :=
  Reversible.link (show Reversible LinkProgram.rules from system.link channel)
    (Reversible.link publication.frame transaction.frame)

private theorem empty {g : IR.Grants} (unused : g.used = false) : g = {} := by
  rcases g with ⟨⟨tx,rx⟩,pub,txn⟩
  simp [IR.Grants.used] at unused
  obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := unused
  rfl

private theorem same {d : Proc} (unused : (!d.capabilities.used)) (ok : Bool) :
    d.capabilities.entry.model = Typing.exits d ok := by
  simp [IR.CapabilityFrame.used] at unused
  obtain ⟨⟨a,b⟩,c⟩ := unused
  simp [Typing.exits,empty a,empty b,empty c]

variable {id : Nat} {p : Checked} {plan : Plan p}

/-- A native call has no declared protocol grants. Regardless of the
    returned data or host memory, its two ordinary continuations retain
    all of the caller’s protocol authorities. -/
theorem Point.provider (pc : Point plan id g d q i x cursor)
    (site : q.code[i]? = some (.step (.call name ts args ws) yes no))
    (resolved : Machine.findProc p name = .ok child) (leaf : child.decl.nativeLeaf = some l) (ok : Bool) :
    Point plan id g d q (if ok then yes else no) x cursor := by
  obtain ⟨_,held,_,found,⟨a,b⟩,parts,enter,_,resume,_⟩ := pc.read site
  cases (find_proc resolved).symm.trans found
  have member : child ∈ p.procs := List.mem_of_find?_eq_some (by simpa only [Checked.findProc?_eq] using found)
  have no := (plan.permits _ member).1 (by simp [leaf])
  have eq := (Typing.Authority.grant_equal.mp enter).trans (same no ok)
  obtain ⟨t,joined,arrive⟩ := resume ok
  rw [← eq] at joined
  have same_ := reversible parts joined
  subst t
  exact .at pc.member arrive held

end Vive.Core.Reference.Interleaving.Authority
