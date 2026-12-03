-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Flow.Model

/-! A scheme attaches symbolic templates to the cases of a loop invariant.
    Check one path per case, then use the potential to compose those
    paths across any number of visits to the selected instructions. -/
namespace Vive.Core.Reference.Library.Adapter.Flow
open Machine

variable {K W V : Type} {I : K → Type}

structure Scheme (I : K → Type) (W V : Type) where
  world : ∀ k, World (I k) W V
  site : K → Site (Template W V) Nat
  result : (k : K) → I k → End Slots Memory
  potential : (k : K) → I k → Nat
  target : K → Target (Template W V) Nat

def Scheme.invariant (g : Scheme I W V) : Invariant (Sigma I) where
  policy y := (g.world y.1 y.2).policy
  state y := (g.site y.1).eval (g.world y.1 y.2)
  result y := g.result y.1 y.2
  potential y := g.potential y.1 y.2

def Scheme.sound (g : Scheme I W V) :=
  ∀ k x, g.invariant.progress ⟨k,x⟩ (g.world k x).units ((g.target k).eval (g.world k x))

/-- A transition can leave private scratch slots unconstrained. The
    destination then receives those slots from the actual preceding
    path. Terminal outputs always use the original environment. -/
def Target.destination (t : Target (Template W V) Nat) (privateSlots : Bool) (e : Env W V) (saved : Slots) :=
  if privateSlots then match t with
    | .more dst => Target.more (dst.eval (e.withSaved saved))
    | .done r => .done (r.eval e)
  else t.eval e

def Scheme.soundFor (g : Scheme I W V) (privateSlots : Bool) :=
  ∀ k x saved, g.invariant.progress ⟨k,x⟩ (g.world k x).units ((g.target k).destination privateSlots (g.world k x) saved)

structure Check (g : Scheme I W V) (p : Checked) (valid : Prop := g.sound) where
  all : List K
  covers : ∀ k, k ∈ all
  reader : (k : K) → Reader (g.world k) p
  sound : valid

abbrev Flexible (g : Scheme I W V) (p : Checked) := Check g p (g.soundFor true)

private def checked {J : Type} (world : World J W V) (p : Checked) (q : CheckedProc)
    (privateSlots : Bool) (src : Site (Template W V) Nat) (dst : Target (Template W V) Nat) (units cost : Nat) :=
  ∀ x, let e := world x
    e.units = units → ∃ saved, (dst.destination privateSlots e saved).reach p q e.policy cost (src.eval e)

variable [DecidableEq W] [DecidableEq V]

private def path? {J : Type} {world : World J W V} (r : Reader world p) (q : CheckedProc)
    (privateSlots : Bool) (src : Site (Template W V) Nat) (dst : Target (Template W V) Nat) :
    Option (Plan (checked world p q privateSlots src dst)) :=
  match dst with
  | .more target => do
    let d ← r.segment? q src.pc target.pc src.frame src.memory (again := true)
    if enabled : privateSlots then
      let chosen ← d.land? target.frame target.memory
      return ⟨chosen.cost,fun _ _ le x eq => by
        rw [←eq] at le
        obtain ⟨slots,hit⟩ := chosen.reaches x
        refine ⟨slots,Target.extend ?_ le⟩
        rw [Target.destination,if_pos enabled]; exact hit⟩
    if h : d.out = target.frame ∧ d.final = target.memory then
      return ⟨d.cost,fun _ _ le x eq => by
        rw [←eq] at le
        refine ⟨(world x).saved,Target.extend ?_ le⟩
        have isSame : (world x).withSaved (world x).saved = world x := rfl
        simp only [Target.destination,Target.eval,isSame,ite_self]
        change Leads _ _ _ _ _ (Adapter.site world q target.pc target.frame x) ((world x).memory target.memory)
        rw [←h.1,←h.2]; exact d.leads x⟩
    none
  | .done target => do
    let raw ← r.from? q src.pc src.frame src.memory
    let d ← raw.finish? target.ok target.out target.final
    return ⟨d.cost,fun _ _ le x eq => by
      rw [←eq] at le
      refine ⟨#[],?_⟩
      simp only [Target.destination,Target.eval,ite_self]
      exact (d.runs x).extend le⟩

private theorem enough (c : Cost) (u : Nat) : c.bound u ≤ max c.fixed c.rate * (u+1) := by
  unfold Cost.bound
  have h := Nat.mul_le_mul_right u (Nat.le_max_right c.fixed c.rate)
  rw [Nat.mul_succ]; omega

@[nospecialize] private def certifyUsing? {g : Scheme I W V} (c : Check g p valid) (s : Bool)
    (sound : g.soundFor s) (q : CheckedProc) : Option (Proof g.invariant p q) := do
  let scheme k := path? (c.reader k) q s (g.site k) (g.target k)
  let plan ← Plan.partition c.all c.covers scheme
  return Proof.ofSteps (rate := max plan.cost.fixed plan.cost.rate) (by
    rintro ⟨k,x⟩
    obtain ⟨saved,step⟩ := plan.proves _ _ (enough ..) k x rfl
    exact ⟨_,_,sound k x saved,step⟩)

def Check.certify? {g : Scheme I W V} (c : Check g p) (q : CheckedProc) :=
  certifyUsing? c false (fun k x _ => c.sound k x) q

def Flexible.certify? {g : Scheme I W V} (c : Flexible g p) (q : CheckedProc) := certifyUsing? c true c.sound q

end Vive.Core.Reference.Library.Adapter.Flow
