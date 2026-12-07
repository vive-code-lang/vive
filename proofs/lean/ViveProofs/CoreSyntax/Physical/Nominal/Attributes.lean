-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Nominal.Power
import ViveProofs.CoreSyntax.Physical.Nominal.Derivations
import ViveProofs.CoreSyntax.Physical.Nominal.Members
import ViveProofs.CoreSyntax.Types.Resolve
import ViveProofs.CoreSyntax.Types.Optional

/-! The attributes of a nominal record combine the lexical
    layout and origin forms with their resolved types and names. -/
namespace ViveProofs.CoreSyntax.Physical.Nominal
open Vive.Core (TypeScope Result)
open Vive.Frontend (RecordSource)
open Vive.Source (RecordMembers)
open Vive.SourceSlots (identifier)
open Header (bind_iff)

def Allowed (r : RecordSource) (m : RecordMembers) :=
  (r.isHostView ∨ r.isHostOwned ∨ r.isVariant) → m.reprC = false ∧ m.alignment = none ∧ m.allocator = none ∧ m.disposer = none

def PeerAllowed (r : RecordSource) (m : RecordMembers) :=
  m.peer.isSome → (r.issuedIn = some r.origin ∧ r.isPrivate ∧ r.isResource = false ∧ r.isVariant = false ∧
    r.isHostView = false ∧ r.isHostOwned = false ∧ m.allocator = none ∧ m.disposer = none)

def LinkName (a b : String) := Header.Name a ∧ b = a

def PairNames (a b : String × String) := LinkName a.1 b.1 ∧ LinkName a.2 b.2

private theorem via_pair (a b : String × String) :
    (do pure (← identifier a.1,← identifier a.2)) = .ok b ↔ PairNames a b := by
  rcases b with ⟨u,v⟩
  simp only [PairNames,LinkName,bind_iff,Header.identifier_iff,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl,rfl⟩; exact ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩
  · rintro ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩; exact ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl,rfl⟩

structure Attributes (scope : TypeScope) (r : RecordSource) (m : RecordMembers) (a : RecordSource.Attributes) : Prop where
  allowed : Allowed r m
  peer : PeerAllowed r m
  aligned : Option.Rel Aligned m.alignment a.alignment
  anchor : Option.Rel (Types.Denotes scope r.params) m.anchor a.anchor
  viaName : Option.Rel LinkName m.viaField a.anchorField
  paired : Option.Rel PairNames m.paired a.pairedFields
  derives : Derivations m.derives a.derives

theorem attributes_iff (scope : TypeScope) (canonical : Members src m) :
    RecordSource.attributes scope.resolve raw m = .ok a ↔ Attributes scope raw m a := by
  have guard_ : ((raw.isHostView || raw.isHostOwned || raw.isVariant) &&
        (m.reprC || m.alignment.isSome || m.allocator.isSome || m.disposer.isSome)) = false ↔ Allowed raw m := by
    simp [Allowed,Bool.and_eq_false_iff,or_assoc,and_assoc]
  have peer_ : (m.peer.isSome && (raw.issuedIn != some raw.origin || !raw.isPrivate || raw.isResource || raw.isVariant || raw.isHostView ||
      raw.isHostOwned || m.allocator.isSome || m.disposer.isSome)) = false ↔ PeerAllowed raw m := by
    simp [PeerAllowed,Bool.and_eq_false_iff,or_assoc,and_assoc]
  have via (x y) := Types.option_iff (x := x) (y := y) identifier LinkName (fun _ _ => Header.identifier_iff)
  have pairs (p) : (m.paired.mapM fun (x,y) => do pure (← identifier x, ← identifier y)) = .ok p ↔
      Option.Rel PairNames m.paired p := by
    apply Types.option_iff
    intro a b
    cases a with | mk x y => exact via_pair (x,y) b
  unfold RecordSource.attributes
  by_cases test : (raw.isHostView || raw.isHostOwned || raw.isVariant) &&
      (m.reprC || m.alignment.isSome || m.allocator.isSome || m.disposer.isSome)
  · rw [if_pos test]
    exact ⟨fun h => by contradiction,fun h => ((Bool.eq_false_iff.mp (guard_.mpr h.allowed)) test).elim⟩
  · have permit := guard_.mp (Bool.eq_false_iff.mpr test)
    simp only [guard_.mpr permit,Bool.false_eq_true,if_false,pure_bind]
    by_cases bad : m.peer.isSome && (raw.issuedIn != some raw.origin || !raw.isPrivate || raw.isResource || raw.isVariant || raw.isHostView ||
      raw.isHostOwned || m.allocator.isSome || m.disposer.isSome)
    · rw [if_pos bad]
      exact ⟨fun h => by contradiction, fun h => ((Bool.eq_false_iff.mp (peer_.mpr h.peer)) bad).elim⟩
    have share := peer_.mp (Bool.eq_false_iff.mpr bad)
    simp only [peer_.mpr share,Bool.false_eq_true,if_false,pure_bind]
    simp only [bind_iff,pure,Except.pure,Except.ok.injEq,
      Types.option_iff RecordSource.readAlignment Aligned (fun _ _ => alignment_iff),
      Types.option_iff (scope.resolve raw.params) (Types.Denotes scope raw.params) (fun _ _ => Types.resolve_iff scope),via,
      derives_iff canonical.derivations.2]
    constructor
    · rintro ⟨_,one,_,two,_,three,_,four,_,five,rfl⟩
      exact ⟨permit,share,one,two,three,(pairs _).mp four,five⟩
    · rintro ⟨_,_,x,y,z,u,v⟩; exact ⟨_,x,_,y,_,z,_,(pairs _).mpr u,_,v,rfl⟩

end ViveProofs.CoreSyntax.Physical.Nominal
