-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Link
import Vive.Core.Reference.Typing.Active

/-! A linked frame preserves the declared roles and types of actual arguments,
    including every promised native reply on well-shaped inputs. -/
namespace Vive.Compiler.Correspondence.Link
open Core Reference
open FrameOccupancy.Composition (Inputs)

theorem SameFrame.symm (h : SameFrame a b) : SameFrame b a :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,h.2.2.2.1.symm,h.2.2.2.2.symm⟩

private def role (d : Proc) (s : Slot) := (s.ty,s.live,d.liveOnExit true s,d.liveOnExit false s)

private theorem atRole (d : Proc) (i : Nat) (h : d.args[i]? = some slot) :
    ((places d)[i]?).map (fun s => (s.ty,s.entry,s.success,s.refusal)) = some (role d slot) := by
  have bound : i < d.args.length := (List.getElem?_eq_some_iff.mp h).1
  have sel : d.slots[i]? = some slot := (List.getElem?_append_left bound).trans h
  simp [places_slots,sel,role]

private theorem roleAt (eq : SameFrame a b) {i : Nat} (hit : a.args[i]? = some x) :
    ∃ y, b.args[i]? = some y ∧ x.ty = y.ty ∧ x.live = y.live ∧
      ∀ ok, a.liveOnExit ok x = b.liveOnExit ok y := by
  have bound : i < b.args.length := eq.1 ▸ (List.getElem?_eq_some_iff.mp hit).1
  let y := b.args[i]
  have selected : b.args[i]? = some y := List.getElem?_eq_getElem bound
  have first := atRole a i hit
  rw [eq.2.1,atRole b i selected] at first
  simp only [role,Option.some.injEq,Prod.mk.injEq] at first
  refine ⟨y,selected,first.1.symm,first.2.1.symm,?_⟩
  intro ok
  cases ok
  · exact first.2.2.2.symm
  · exact first.2.2.1.symm

/-- For fixed record declarations, entry inputs depend only on the
    parameter types and occupancy in argument order. -/
theorem transferInputs [Resources] (input : Inputs rs a args) (arity : a.args.length = b.args.length)
    (same : ∀ {i : Nat} {v : Slot}, b.args[i]? = some v →
      ∃ u, a.args[i]? = some u ∧ u.ty = v.ty ∧ u.live = v.live) : Inputs rs b args := by
  refine ⟨input.arity.trans arity,?_,?_,?_⟩
  · intro i v seen
    obtain ⟨u,hit,_,mode⟩ := same seen
    exact (input.present _ _ hit).trans mode
  · intro i v seen live view
    obtain ⟨u,hit,ty,mode⟩ := same seen
    exact input.views _ _ hit (mode.trans live) (by rwa [ty])
  · intro i v seen live
    obtain ⟨u,hit,ty,mode⟩ := same seen
    rw [←ty]
    exact input.stored _ _ hit (mode.trans live)

theorem SameFrame.inputs (eq : SameFrame a b) (init : Inputs rs b args) : Inputs rs a args := by
  apply transferInputs init eq.1.symm
  intro i x seen
  obtain ⟨y,hit,ty,live,_⟩ := roleAt eq seen
  exact ⟨y,hit,ty.symm,live.symm⟩

theorem SameFrame.reply (eq : SameFrame a b) (leaf : a.nativeLeaf = b.nativeLeaf)
    (done : Typed.Reply rs b args ok vals) : Typed.Reply rs a args ok vals := by
  intro init
  obtain ⟨promise,roles⟩ := done (eq.symm.inputs init)
  refine ⟨?_,?_⟩
  · simpa only [Typed.PromisedExit,Proc.withoutRefusal,leaf] using promise
  · intro i x hit
    obtain ⟨y,selected,ty,_,live⟩ := roleAt eq hit
    rw [ty,live ok]
    exact roles i y selected

theorem Certificate.frame (c : Certificate p q rename n mode) (first : p.findProc? n = some a)
    (last : q.findProc? (rename n) = some b) : SameFrame a.decl b.decl := by
  obtain ⟨_,_,h,k,pair⟩ := c.valid.pair c.contains
  cases Option.some.inj (first.symm.trans h)
  cases Option.some.inj (last.symm.trans k)
  exact pair.2.2.2.1

private theorem names (h : certify p q rename n mode = .ok c) :
    c.names = p.procs.map (·.decl.name) := by
  unfold certify at h
  dsimp only at h
  split at h
  · obtain ⟨_,_,done⟩ := Result.bind_ok h
    cases done
    rfl
  · contradiction

theorem supplies (h : certify p q rename n mode = .ok c) (same : p.records = q.records)
    (given : Provider.Supplies q oracle (Typed.Reply q.records)) :
    Provider.Supplies p oracle (Typed.Reply p.records) := by
  intro name proc leaf found native args mem host out next answer
  have hit := Provider.resolved found
  have included : name ∈ c.names := by
    rw [names h]
    exact List.mem_map.mpr ⟨proc,List.mem_of_find?_eq_some hit,by simpa using List.find?_some hit⟩
  obtain ⟨a,b,left,right,pair⟩ := c.valid.pair included
  rw [Checked.findProc?_eq,hit] at left
  cases Option.some.inj left
  rw [same]
  exact pair.2.2.2.1.reply pair.2.1 (given (rename name) b leaf (by simp only [Machine.findProc,right])
    (pair.2.1.symm.trans native) args mem host out next answer)

end Vive.Compiler.Correspondence.Link
