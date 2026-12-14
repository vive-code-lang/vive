-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Workers

namespace Vive.Core.Reference.ByteOrigin
open Interleaving
variable {p : Checked} {q : CheckedProc} {s t : Slots} {i y n : Nat} {tag : Bool}

/-- Scheduler decisions represented outside ordinary runOp. -/
inductive Signal (d : Proc) (op : Op) (slots : Slots) : Bool → Slots → Prop
  | denied (allowed : MayDeny op) : Signal d op slots false slots
  | actual (update : Provider.Observed d op slots ok out) : Signal d op slots ok out

private theorem Signal.size (sig : Signal d op s tag t) : t.size = s.size := by
  cases sig <;> first | rfl | exact Provider.Observed.size (by assumption)

private theorem Signal.regular (sig : Signal d op s tag t) : OctetLifetime.staticStep op := by
  cases sig <;> rename_i proof <;> cases proof <;> rfl

private theorem Signal.unchanged (sig : Signal q.decl op s tag t)
    (old : Schedule.preserves p q.decl i (.step op y n)) : t[i]? = s[i]? := by
  cases sig with
  | denied => rfl
  | actual seen => exact Schedule.scheduled_kept old seen

private theorem Signal.preserves (sig : Signal q.decl op s tag t)
    (old : OctetLifetime.stable p (OctetLifetime.table q) live (.step op y n)) : OctetLifetime.Same q live s t := by
  intro j member
  apply sig.unchanged (p := p) (y := y) (n := n)
  have ok := OctetLifetime.stable_at old member
  cases sig <;> rename_i proof <;> cases proof <;> exact ok

variable [Measure]

private theorem Signal.labels (sig : Signal q.decl op s tag t) (i : Nat) :
    after p q r tag i op = fromSlots p q r tag i op := by
  cases sig <;> rename_i proof <;> cases proof <;> rfl

private theorem Signal.paths (sig : Signal q.decl op s tag t) (route : routed p q tag i op = some ids) :
    ScaledRoute p q s t i ids := by
  have path : routed p q tag i op = (if Schedule.preserves p q.decl i (.step op 0 0) then some [i] else none).filter (compatible p q i) := by
    cases sig <;> rename_i proof <;> cases proof <;> rfl
  rw [path] at route
  obtain ⟨ids, fits⟩ := Option.filter_eq_some.mp route
  split at ids <;> cases ids
  exact (Routed.kept (sig.unchanged (by assumption))).scales fits

theorem State.signal (state : State p outside post f ks holds) (typed : Typed p f)
    (at_ : f.proc.code[f.pc]? = some (.step op y n)) (sig : Signal f.proc.decl op f.slots tag t) :
    State p outside post {f with pc := if tag then y else n,slots := t} ks holds := by
  obtain ⟨args,ctx⟩ := state
  obtain ⟨_,pos,_⟩ := ctx.position
  obtain ⟨edge,keep⟩ := OctetLifetime.steady sig.regular (pos.loans.body.edge at_ tag)
  apply ctx.keep sig.size edge (sig.preserves keep)
  have pre := pos.origins.all pos.loans.width typed
  apply Knows.widen _ (pos.body.step at_ tag).2.2
  intro i _ v member
  dsimp only
  rw [sig.labels]
  exact transported pre (fun _ route => sig.paths route) member

end Vive.Core.Reference.ByteOrigin
