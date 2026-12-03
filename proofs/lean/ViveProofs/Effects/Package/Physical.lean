-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Physical.Expansion
import ViveProofs.Effects.Package.Physical.Retention
import ViveProofs.Effects.Package.Implementation
import ViveProofs.Surface.Rewrite.Scopes

/-! S-EFFECT-001 in the physical package pass. The identity of a
    terminal body and both of its bounds survive materialization.
    A public forwarding body reports its nearest shared header's
    callable grant at the returned checked row. -/
namespace ViveProofs.Effects.Package.Physical
open Vive.Surface
open Vive.Surface.Package
open Generation (InBody LocalScope)
open Vive.Core.Result (bind_ok)

def Plain (b : FunctionBody) := ∀ t bs, b ≠ .forwarding t bs

theorem rewritten (read : resolvedBody ctx ps a = .ok b) : (Plain a → Plain b) ∧ (InBody a ↔ InBody b) := by
  cases a <;> simp only [resolvedBody] at read
  case statements =>
    obtain ⟨ys,eq,read⟩ := bind_ok read
    cases read
    exact ⟨by simp [Plain],ViveProofs.Surface.Rewrite.block_scope eq⟩
  case forwarding t args =>
    obtain ⟨_,_,read⟩ := bind_ok read
    obtain ⟨_,_,read⟩ := bind_ok read
    cases read
    exact ⟨fun h => (h t args rfl).elim,Iff.rfl⟩
  case framed =>
    obtain ⟨_,_,read⟩ := bind_ok read
    cases read
    exact ⟨by simp [Plain],Iff.rfl⟩
  all_goals cases read; exact ⟨id,Iff.rfl⟩

theorem Present.checked (mem : Present units p d) (body : d.value = .function fn) (known : fn.typeParameters = #[])
    (checked : CheckedEffects units pub m) : ∃ row ∈ m.functions, row.path = p ∧ row.decl = d := by
  obtain ⟨u,unit,seen⟩ := mem
  let w : Elaboration.Work := ⟨p,d,fn,u.statementHeads⟩
  have original : Generation.Authored units w := ⟨(p,u),unit,d,seen,fn,body,by simp [known],rfl⟩
  exact checked.order.authored original

/-- A shared direct implementation passes through name rewriting,
    physical forwards and the checked pipeline. The scope judgment
    refers to its original syntax before qualification. -/
theorem implementation (link : Implementation.Link ctx d shared bound #[] r)
    (source : Implementation.original? d = some b) (plain : Plain b)
    (mem : Present inputs p r) (one : Unshadowed inputs r) (fw : resolveForwards inputs s contracts = .ok units)
    (ok : Pipeline.checkUnits units imports_ provider pub ext own refusal params = .ok result) :
    ∃ row ∈ result.checked.functions, row.path = p ∧ row.decl = r ∧ (LocalScope row ↔ InBody b) ∧
      Implementation.Honors result.checked row shared bound := by
  obtain ⟨fn,src,decl,paired,types,val,change_⟩ := link.entry
  cases Option.some.inj (source.symm.trans val)
  obtain ⟨normal,scope⟩ := rewritten change_
  have at_ := terminal fw mem one decl (normal plain)
  have accepted := (pipeline ok).source
  obtain ⟨row,hit,path,same⟩ := at_.checked decl types accepted
  have row_ : row.decl.value = .function fn := by rw [same,decl]
  exact ⟨row,hit,path,same,by simpa [LocalScope,row_] using scope.symm,Implementation.honors accepted hit row_ paired⟩

/-- A public alias has the same reported mask as its selected
    contract, independent of the number of forwarding hops. -/
theorem public_alias (resolve : resolveForwards inputs s contracts = .ok units) (mem : Present inputs p d)
    (single : Unshadowed inputs d) (src : d.value = .function alias_) (call : alias_.body = .forwarding t bs)
    (normal : alias_.typeParameters = #[]) (vis : d.isPublic)
    (ok : Pipeline.checkUnits units imports_ provider pub ext own refusal params = .ok result) :
    ∃ ds k base fn, Expansion s contracts inputs d t ds k base fn ∧ ∃ row ∈ result.checked.functions,
      row.path = p ∧ row.decl = {d with value := .function fn} ∧ row.effects = Effects.grants base.effects := by
  obtain ⟨ds,k,base,fn,expand,types,loc⟩ := expansion resolve mem single src call
  have checked := pipeline ok
  obtain ⟨row,member,path,eq⟩ := loc.checked rfl (types.trans normal) checked.source
  have grant := checked.grants member (.inl (by rwa [eq]))
  refine ⟨ds,k,base,fn,expand,row,member,path,eq,?_⟩
  rw [grant]
  simp only [Vive.Surface.Effects.annotation,eq,expand.effects]

end ViveProofs.Effects.Package.Physical
