-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Substitution
import Vive.Core.Typing.Rules

/-! A storable specialization excludes scoped positions. A product
    with two anchors assigns its positions to named fields. -/
namespace Vive.Core.Typing

theorem Env.member (g : Env) (inside : i < g.slots.size) : (g.slot i,i) ∈ g.slots.toList.zipIdx := by
  apply List.mem_zipIdx_iff_getElem?.mpr
  simp [Env.slot,inside]

theorem Signature.declared (sig : Signature g) (bound : i < g.slots.size) :
    SlotType g.records g.caller.params (g.ty i) ∧ RootsMatch g (g.slot i) := by
  obtain ⟨shape,roots,_⟩ := sig.2.2.2.2.2.2.2 _ (g.member bound)
  exact ⟨shape,roots⟩

theorem fields_own {g : Env} (p : g.fields t = some ts) : t.isLoan = false := by
  cases t <;> first | contradiction | rfl

theorem payload_owns {g : Env} (p : g.payload t tag opening false = some ts) : t.isLoan = false := by
  cases t <;> first | contradiction | rfl
structure Anchors (r : Record) : Prop where
  projection : r.anchorField.isSome → r.anchor.isSome
  paired : r.pairedFields.isSome → r.anchor.isNone
  product : r.pairedFields.isSome → r.cases.isEmpty

theorem Anchors.direct (h : Anchors r) (empty : r.anchor = none) : r.anchorField = none := by
  cases f : r.anchorField
  · rfl
  have present := h.projection (by simp [f])
  simp [empty] at present

theorem Anchors.single (flags : ∀ r ∈ rs, Anchors r) (hit : Ty.scopeRoot? t rs = some root) :
    Ty.scopedRoots? t rs = some (.single root) := by
  cases t <;> try contradiction
  case destination => cases Option.some.inj hit; rfl
  rename_i n args
  obtain ⟨r,found,read⟩ := Option.bind_eq_some.mp hit
  change findDecl? rs Record.name n = some r at found
  have mem := List.mem_of_find?_eq_some (show rs.find? (·.name == n) = some r from by simpa [findDecl?] using found)
  have owner : r.anchor.isSome := by
    cases opt : r.anchor
    · change (r.anchor.bind _) = some root at read
      simp [opt] at read
    exact rfl
  have pair : r.pairedFields = none := by
    cases opt : r.pairedFields
    · rfl
    have no := (flags r mem).paired (by simp [opt])
    cases r.anchor <;> simp_all
  have clear : r.pairRoots? rs args = none := by simp [Record.pairRoots?,Record.pairIndices?,pair]
  unfold Ty.scopedRoots?
  dsimp only
  change (findDecl? rs Record.name n).bind _ = some (ScopedRoots.single root)
  rw [found]; dsimp only [Option.bind]
  rw [clear]
  dsimp only
  rw [read]; rfl

theorem Formed.noLoan (ty : Formed lookup ps b t) : t.isLoan = false := by cases ty <;> rfl

private theorem nominal_unscoped (hit : findDecl? rs Record.name n = some r) (no : r.isScoped = false) :
    (Ty.named n args).scopedRoots? rs = none := by
  have none_ : r.anchor = none ∧ r.pairedFields = none := by simpa [Record.isScoped] using no
  have pair : r.pairRoots? rs args = none := by simp [Record.pairRoots?,Record.pairIndices?,none_.2]
  unfold Ty.scopedRoots?
  dsimp only
  change (findDecl? rs Record.name n).bind _ = none
  rw [hit]
  dsimp only [Option.bind]
  rw [pair]
  change (r.anchor.bind _).bind _ = none
  rw [none_.1]; rfl

theorem Formed.unscoped (ty : Formed (findDecl? rs Record.name) ps false t) : t.scopedRoots? rs = none := by
  cases ty with
  | named hit _ _ _ allowed _ => exact nominal_unscoped hit (Bool.eq_false_iff.mpr (fun h => Bool.noConfusion (allowed h)))
  | _ => rfl

theorem Formed.unanchored (ty : Formed (findDecl? rs Record.name) ps false t) : t.scopeRoot? rs = none := by
  cases ty with
  | @named n r _ args hit _ _ _ allowed _ =>
    have disabled : r.isScoped = false := Bool.eq_false_iff.mpr (fun h => Bool.noConfusion (allowed h))
    have no : r.anchor = none ∧ r.pairedFields = none := by simpa [Record.isScoped] using disabled
    change (findDecl? rs Record.name n).bind _ = none
    rw [hit]
    change r.anchor.bind _ = none
    rw [no.1]; rfl
  | _ => rfl

theorem Signature.scoped (h : Signature g) (bound : i < g.slots.size)
    (roots : (g.roots i).isSome) (notLoan : (g.ty i).isLoan = false) : ((g.ty i).scopedRoots? g.records).isSome := by
  have valid := (h.declared bound).2
  cases eq : ((g.ty i).scopedRoots? g.records) <;> try rfl
  unfold Env.ty at eq
  simp only [Typing.RootsMatch,eq] at valid
  have some_ : (g.slot i).origins.isSome := by
    cases o : (g.slot i).origins <;> first | rfl | simp [Env.roots,Typing.origins,o] at roots
  exact Bool.noConfusion (notLoan.symm.trans (valid some_).1)

def pairedRole (r : Record) (f : Field) := r.pairedFields.any fun (a,b) => f.name == a || f.name == b

theorem Nominal.positions (nom : Nominal rs r) (flags : Anchors r) (host : r.isHostView = false) (empty : r.anchor = none)
    (subst : BindsTypes (findDecl? rs Record.name) r.params ps args) (member : f ∈ r.fields) :
    (f.ty.subst args).isLoan = false ∧ (((f.ty.subst args).scopedRoots? rs).isSome → pairedRole r f) := by
  have valid := nom.2.2.2 f member
  simp [FieldType,flags.direct empty,host,Record.sameRootField,empty] at valid
  change Formed (findDecl? rs Record.name) r.params (pairedRole r f) f.ty at valid
  rcases valid.substitute subst with positioned | stored
  · refine ⟨positioned.noLoan,fun issued => ?_⟩
    cases eq : pairedRole r f
    · rw [eq] at positioned
      rw [positioned.unscoped] at issued
      contradiction
    · rfl
  · exact ⟨stored.noLoan,fun issued => by rw [stored.unscoped] at issued; contradiction⟩

end Vive.Core.Typing
