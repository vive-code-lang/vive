-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Composition.Sound
import Vive.Core.Reference.Provider.Prefix
import Vive.Core.Reference.Provider.Ownership

/-! Carry a machine invariant across ordinary steps and typed foreign calls. -/
namespace Vive.Core.Reference.Provider
open FrameOccupancy
open Composition (Certificate Inputs)

abbrev ResponseLaw := CheckedProc → Slots → Memory → Effect → Prop
variable {p : Checked} {q : CheckedProc} {oracle : Oracle σ} {args : Slots}

/-- Only a reply to a typed invocation carries obligations. -/
private def received (p : Checked) (oracle : Oracle σ) (response : ResponseLaw) :=
  ∀ name q leaf, Machine.findProc p name = .ok q → q.decl.nativeLeaf = some leaf →
    ∀ args m host out final, Inputs p.records q.decl args → oracle leaf args m host out final →
      response q args m out

def TypedReplies (p : Checked) (oracle : Oracle σ) (response : ResponseLaw) :=
  received p oracle fun q args m out => Composition.Supply p.records q.decl args out.ok out.slots ∧ response q args m out

def DirectReplies (p : Checked) (oracle : Oracle σ) :=
  received p oracle fun q args m out => direct q.decl ∧ Contract (stored p.records) q.decl args m out

theorem DirectReplies.typed (host : DirectReplies p oracle)
    (answer : ∀ {name q leaf args m out}, p.findProc? name = some q → q.decl.nativeLeaf = some leaf →
      args.size = q.decl.args.length → Contract (stored p.records) q.decl args m out → response q args m out) :
    TypedReplies p oracle response := by
  intro name q leaf at_ native args m state out final typed ran
  obtain ⟨abi,result⟩ := host name q leaf at_ native args m state out final typed ran
  exact ⟨result.supply abi,answer (Checked.findProc?_eq p name ▸ resolved at_) native typed.arity result⟩

theorem TypedReplies.closed : TypedReplies p (@Provider.closed σ) response :=
  fun _ _ _ _ _ _ _ _ _ _ _ no => no.elim

/-- The caller gives both transition rules at a reachable typed frame. -/
def Preserves (p : Checked) (policy : RunPolicy) (q : CheckedProc) (args : Slots)
    (response : ResponseLaw) (holds : Machine.Next → Prop) :=
  ∀ f ks m, Current p policy (Composition.Supply p.records) q (entrySlots q args) f ks → holds (.next f ks m) →
    (∀ {next}, Machine.advance p policy f ks m = .ok next → holds next) ∧
    (∀ {name ts xs ws y n callee actual parents out},
      f.proc.code[f.pc]? = some (.step (.call name ts xs ws) y n) →
      Machine.findProc p name = .ok callee → prepareCall f.slots xs ws = .ok (some (actual,parents)) →
      response callee actual m out → holds (.next (resume f xs parents y n out) ks out.mem))

variable (rules : Preserves p policy q args response holds)
  (cert : Certificate src p name hosted) (found : p.findProc? name = some q)
  (typed : Inputs p.records q.decl args) (host : TypedReplies p oracle response)
include rules cert found typed host

private theorem one (path : Current p policy (Composition.Supply p.records) q (entrySlots q args) f ks)
    (state : holds (.next f ks m)) (step : Step p policy oracle f ks m before next final) :
    validNext p policy (Composition.Supply p.records) q (entrySlots q args) next ∧ holds next := by
  obtain ⟨machine,reply⟩ := rules f ks m path state
  cases step with
  | ordinary raw =>
    have closed : Step p policy (@Provider.closed Unit) f ks m () next () := .ordinary raw
    exact ⟨closed.valid (fun _ _ _ _ _ _ _ _ _ _ bad => bad.elim) path,machine raw⟩
  | foreign call =>
    cases call with
    | dispatch site prep target leaf observed =>
      have actuals := cert.prepare found typed path site target prep
      obtain ⟨output,valid⟩ := host _ _ _ target leaf _ _ _ _ _ actuals observed
      obtain ⟨_,saved,seen⟩ := path
      exact ⟨⟨_,saved,.native seen site prep (resolved target) leaf output⟩,reply site target prep valid⟩

theorem Preserves.prefix (start : holds (.next (Machine.frame q args) [] m))
    (ran : Prefix p policy oracle q args m before f ks n final) :
    Current p policy (Composition.Supply p.records) q (entrySlots q args) f ks ∧ holds (.next f ks n) := by
  induction ran with
  | begin => exact ⟨⟨_,.root,.entry⟩,start⟩
  | next _ step ih => exact one rules cert found typed host ih.1 ih.2 step

theorem Preserves.finish (path : Current p policy (Composition.Supply p.records) q (entrySlots q args) f ks)
    (state : holds (.next f ks m)) (ran : Execution p policy oracle f ks m before result n final) :
    holds (.stop result n) := by
  induction ran with
  | stop step => exact (one rules cert found typed host path state step).2
  | next step _ ih =>
    obtain ⟨current,after⟩ := one rules cert found typed host path state step
    exact ih current after

end Vive.Core.Reference.Provider
