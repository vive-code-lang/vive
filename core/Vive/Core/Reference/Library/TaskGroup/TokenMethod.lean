-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Methods
import Vive.Core.Reference.Interleaving.CallTree.Caller

/-! The actual creation and retirement methods around a
    group are ordinary calls. Their method summaries and
    the reached atomic effects determine both their visible
    slots and their effect on the full provider store. -/
namespace Vive.Core.Reference.Library.TaskGroup

open Dialogue (Target visible)
open Interleaving.CallTree (cut cut_at Selection serial projectedOracle)
open Interleaving.Hosted (Driver)
open Cancellation (Registry Change Response packed put)

structure TokenMethod (p : Checked) (op : Cancellation.Operation) where
  dst : Target
  method : Atomic p dst op
  body : Selection p method.name serial

def tokenMethod? (p : Checked) (dst : Target) (op : Cancellation.Operation) : Option (TokenMethod p op) := do
  let method ← atomic? p dst op
  return ⟨dst,method,←Interleaving.CallTree.select? p method.name serial⟩


def opened (before : Store) (key : UInt64) (flag : Bool) := {before with tokens := put before.tokens key (some (token 0 flag))}
variable {key : UInt64}
@[simp] theorem opened_live : (opened before key flag).tokens key = some (token 0 flag) := by simp [opened,put]

variable {d : Driver σ} {load : σ → Store} {p : Checked} {h k : Store}
  (given : Ports p (projectedOracle d load) id j ty)
include given

theorem TokenMethod.transfer (f : TokenMethod p op)
    (call_ : cut d load p policy (.external f.method.name) (op.arguments key) m h out k) :
    ∃ e, Response key op e (visible (op.arguments 0).size (.returned out.ok out.slots)) ∧
      Change h.tokens e k.tokens ∧ k.bank = h.bank ∧ k.shares = h.shares ∧ out.mem = m := by
  have actual := (cut_at f.method.found f.method.ordinary).mp call_
  have local_ := f.body.serialized f.method.found f.method.ordinary actual
  exact f.method.effect given ((f.method.toMethod.execution f.method.ordinary).mpr local_)

theorem TokenMethod.created (f : TokenMethod p .create)
    (call_ : cut d load p policy (.external f.method.name) #[none] m h out k) :
    out.mem = m ∧ ((out.ok = false ∧ Prefix #[none] out.slots ∧ k = h) ∨
      ∃ key, out.ok = true ∧ Prefix #[packed key] out.slots ∧ h.tokens key = none ∧ k = opened h key false) := by
  obtain ⟨e,res,update,bank,shares,mem⟩ := f.transfer given (key := 0) call_
  refine ⟨mem,?_⟩
  generalize eq : Dialogue.visible _ _ = raw at res
  generalize final_ : k.tokens = after at update
  cases res with
  | created =>
    cases update with | created fresh =>
    obtain ⟨yes,see⟩ := Scheduled.visible_prefix (expected := #[packed _]) eq
    exact .inr ⟨_,yes,see,fresh,Store.ext bank shares final_⟩
  | refused =>
    cases update
    obtain ⟨no,see⟩ := Scheduled.visible_prefix (expected := #[none]) eq
    exact .inl ⟨no,see,Store.ext bank shares final_⟩

theorem TokenMethod.released (f : TokenMethod p .release) (fresh : h.tokens key = none)
    (call_ : cut d load p policy (.external f.method.name) #[packed key] m (opened h key flag) out k) :
    out.mem = m ∧ out.ok = true ∧ Prefix #[none] out.slots ∧ k = h := by
  obtain ⟨e,res,update,bank,shares,mem⟩ := f.transfer given (key := key) call_
  generalize eq : Dialogue.visible _ _ = raw at res
  cases res
  obtain ⟨yes,see⟩ := Scheduled.visible_prefix (expected := #[none]) eq
  refine ⟨mem,yes,see,Store.ext bank shares ?_⟩
  generalize final_ : k.tokens = after at update
  cases update with | released live =>
  rw [opened_live,Option.some.injEq] at live
  rw [←live]
  funext i
  by_cases hit : i = key <;> simp [opened,token,put,Cancellation.release,fresh,hit]

theorem TokenMethod.signals (f : TokenMethod p .request)
    (call_ : cut d load p policy (.external f.method.name) #[packed key] m (opened h key flag) out k) :
    out.mem = m ∧ out.ok = true ∧ Prefix #[packed key] out.slots ∧ k = opened h key true := by
  obtain ⟨e,res,update,bank,shares,mem⟩ := f.transfer given (key := key) call_
  generalize eq : Dialogue.visible _ _ = raw at res
  cases res
  obtain ⟨yes,see⟩ := Scheduled.visible_prefix (expected := #[packed key]) eq
  refine ⟨mem,yes,see,Store.ext bank shares ?_⟩
  generalize final_ : k.tokens = after at update
  cases update with | set live =>
  rw [opened_live,Option.some.injEq] at live
  rw [←live]
  exact put_twice

theorem TokenMethod.reads (f : TokenMethod p .requested)
    (call_ : cut d load p policy (.external f.method.name) #[packed key,none] m (opened h key flag) out k) :
    out.mem = m ∧ out.ok = true ∧ Prefix #[packed key,word (if flag then 1 else 0)] out.slots ∧ k = opened h key flag := by
  obtain ⟨e,res,update,bank,shares,mem⟩ := f.transfer given (key := key) call_
  generalize eq : Dialogue.visible _ _ = raw at res
  cases res
  generalize final_ : k.tokens = after at update
  cases update with | load live =>
  rw [opened_live,Option.some.injEq] at live
  rw [←live] at eq
  obtain ⟨yes,see⟩ := Scheduled.visible_prefix (expected := #[packed key,word _]) eq
  exact ⟨mem,yes,see,Store.ext bank shares final_⟩

end Vive.Core.Reference.Library.TaskGroup
