-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Seek

/-!
# Lexical bindings in a physical phase

The validator proposes homes and constants for the values captured
at a loop boundary. To check the proposal, substitute those homes
in the canonical lexical round. Its tests and arguments then evaluate
to the same values in the physical frame.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

def snapshot (ps : List Placement) (slots : Slots) :=
  (ps.map fun p => p.atom.value ⟨slots,[]⟩).toArray

@[simp] theorem snapshot_size (ps : List Placement) (s : Slots) : (snapshot ps s).size = ps.length := by
  simp [snapshot]

theorem snapshot_homes (n : Nat) (s : Slots) : snapshot (homes n) s = (entire n).project s := by
  apply Array.ext (by simp [homes,entire])
  intro i hi _
  simp [snapshot,homes,Placement.atom,Atom.value,Projection.project,entire]

def relocate (ps : List Placement) : Atom → Atom
  | .input i => (ps[i]?.map Placement.atom).getD .vacant
  | .binary op x y => .apply op (relocate ps x) (relocate ps y)
  | .division r x y => .division r (relocate ps x) (relocate ps y)
  | .alternative tag v => .alternative tag (relocate ps v)
  | .consField x y => .consField (relocate ps x) (relocate ps y)
  | .field v i => .field (relocate ps v) i
  | .element x y => .element (relocate ps x) (relocate ps y)
  | .deref v => .deref (relocate ps v)
  | .reference v => .reference (relocate ps v)
  | .length v => .length (relocate ps v)
  | .present v => .present (relocate ps v)
  | .window x y z => .window (relocate ps x) (relocate ps y) (relocate ps z)
  | a => a

theorem relocate_value (ps : List Placement) (a : Atom) :
    (relocate ps a).value ⟨s,xs⟩ = a.value ⟨snapshot ps s,xs⟩ := by
  induction a with
  | input i =>
    cases hit : ps[i]? with
    | some p =>
      simp only [relocate,hit,Option.map_some,Option.getD_some,Atom.value,snapshot,
        Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.getElem?_map]
      cases p <;> rfl
    | none =>
      simp [relocate,hit,Atom.value,snapshot,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
      rfl
  | vacant | reply | literal | emptyRecord => rfl
  | binary _ _ _ a b | division _ _ _ a b | consField _ _ a b | element _ _ a b =>
    simp only [relocate,Atom.apply_value,Atom.value,a,b]
  | deref _ h | present _ h | field _ _ h | length _ h | reference _ h | alternative _ _ h =>
    simp only [relocate,Atom.value,h]
  | window _ _ _ a b c =>
    simp only [relocate,Atom.value,a,b,c]

def localTape (ps : List Placement) (s : Slots) (read : Responses) (prior : List Exchange) : Tape :=
  ⟨snapshot ps s,prior.map (project read)⟩

variable {read : Responses}

private theorem local_eq : localTape ps s read prior = initial ps.length read (snapshot ps s) prior := by
  unfold localTape initial
  rw [←snapshot_size ps s,entire_project]

theorem displayed {prior future : List Exchange} {ps : List Placement}
    (valid : visible ps.length (ranges read prior) x) :
    x.value (localTape ps s read prior) = (relocate ps x).value ⟨s,prior ++ future⟩ := by
  rw [local_eq,relocate_value]
  exact same valid

def carried (ps : List Placement) (bs : List Binding) := bs.map fun b => {b with value := relocate ps b.value}

theorem Packet.actual {ps : List Placement} {prior future : List Exchange} (p : Packet)
    (ok : p.visible ps.length (ranges read prior))
    (args : Fits ⟨s,prior ++ future⟩ (carried ps p.bindings) out) (fits : p.shape.accepts out) :
    p.values (localTape ps s read prior) = p.shape.projection.project out := by
  rw [local_eq]
  apply Packet.agrees p ok (future := future) _ fits
  intro b hit
  rw [←relocate_value]
  exact args _ (List.mem_map.mpr ⟨b,hit,rfl⟩)

def available (width : Nat) (prior : List Projection) (t : Test) :=
  visible width prior t.lhs && visible width prior t.rhs

def relocated (ps : List Placement) (t : Test) : Test := ⟨t.cmp,relocate ps t.lhs,relocate ps t.rhs⟩

theorem tested {ps : List Placement} {prior future : List Exchange} {t : Test}
    (ok : available ps.length (ranges read prior) t) :
    t.value (localTape ps s read prior) = (relocated ps t).value ⟨s,prior ++ future⟩ := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  simp only [Test.value,relocated,Atom.word?,displayed (future := future) a,displayed (future := future) b]

theorem captured {ps : List Placement} {prior future : List Exchange} {xs : List Atom}
    (ok : xs.all (visible ps.length (ranges read prior)))
    (stored : Saved ⟨s,prior ++ future⟩ (xs.map (relocate ps)) layout out) :
    capture (localTape ps s read prior) xs = snapshot layout out := by
  unfold capture snapshot
  rw [stored.recovered [],List.map_map]
  apply congrArg List.toArray
  apply List.map_congr_left
  exact fun a h => displayed (List.all_eq_true.mp ok a h)

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
