-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Behavior.Maximal
import ViveProofs.Expressions.Behavior.UniqueHistory

/-! For a single-valued provider and a functional publication
    interface, every maximal observation of this invocation is
    identical, including the recorded native history. -/
namespace ViveProofs.Expressions.Behavior
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical.SmallStep.Requested (Watcher Pending)
open Region.Reference (World)
open History (Journal Receipt)

variable {o : Provider.Oracle σ} {ports : Interface α}

private theorem apart {e : End α} (unique : Provider.Functional o) (final : e.complete)
    (left : reference g policy o q ports w (.at_ log e z)) (right : reference g policy o q ports w (.forever t)) : False := by
  have finished := (finite_iff e).mpr ⟨log,left⟩
  obtain ⟨_,ran,_⟩ := seen final finished
  exact Last.finite (o := o) unique ran (infinite_iff.mpr ⟨t,right⟩)

private theorem equal {e e' : End α} (unique : Provider.Functional o) (role : ports.functional)
    (final : e.complete) (end_ : e'.complete) (a : reference g policy o q ports w (.at_ log e z))
    (b : reference g policy o q ports w (.at_ log' e' z')) : e = e' ∧ z = z' ∧ log = log' := by
  obtain ⟨_,first,h⟩ := seen final a
  obtain ⟨_,last,k⟩ := seen end_ b
  obtain ⟨rfl,same⟩ := Last.unique (o := logging o) (fixed (o := o) unique) first last
  exact ⟨End.unique role h k,congrArg (fun x : World (σ × Log σ) => (x.1,x.2.1)) same,congrArg (fun x => x.2.2) same⟩

theorem exclusive (specific : Provider.Functional o) (one : ports.functional) : Exclusive (reference g policy o q ports w) := by
  rintro (_|_) (_|_) h k a b
  · obtain ⟨rfl,rfl,rfl⟩ := equal (o := o) specific one h k a b
    rfl
  · exact (apart (o := o) specific h a b).elim
  · exact (apart (o := o) specific k b a).elim
  · exact congrArg Observation.forever (unique_history (o := o) specific a b)

structure Guarantee (o : Provider.Oracle σ) (src worker : Observation α σ → Prop) : Prop where
  same : ∀ obs, src obs ↔ worker obs
  exists_ : ∃ obs, obs.maximal ∧ src obs ∧ worker obs
  unique : Provider.Functional o → ∀ a b, a.maximal → b.maximal → src a → worker b → a = b

theorem guarantee {src worker : Observation α σ → Prop} (has : Covered g policy o q ports w)
    (one : ports.functional) (same : ∀ obs, src obs ↔ worker obs)
    (selected : ∀ obs, worker obs ↔ reference g policy o q ports w obs) : Guarantee o src worker where
  same := same
  exists_ := by
    obtain ⟨obs,final,hit⟩ := exhaustive has
    exact ⟨obs,final,(same obs).mpr ((selected obs).mpr hit),(selected obs).mpr hit⟩
  unique := fun fixed a b h k left right =>
    exclusive (o := o) fixed one h k ((selected a).mp ((same a).mp left)) ((selected b).mp right)

end ViveProofs.Expressions.Behavior
