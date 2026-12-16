-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Sites.Issued

/-! An allocated terminal operation is the exact return or fault
    decoded at its resolver PC. Its original row is still present. -/
namespace ViveProofs.Diagnostics.Sites
open Vive.Core

def terminal : Instr → Option (List String)
  | .ret true => some ["return","ok"]
  | .ret false => some ["return","err"]
  | .fault => some ["fault"]
  | _ => none

private theorem same_action (done : terminal ins = some words) : action ins = ins := by
  cases ins <;> first | contradiction | rfl

private theorem take_action (done : terminal ins = some words) (match_ : action old = ins) : old = ins := by
  subst ins
  cases old <;> first | contradiction | rfl

private theorem take_read {r : ReadMap} (done : terminal ins = some words) (match_ : r.instruction old = ins) : old = ins := by
  subst ins
  cases old <;> first | contradiction | rfl

private theorem control (h : CoreSyntax.Decode.Control label words ins) (done : terminal ins = some text) :
    words = text := by
  cases h <;> first | contradiction | exact Option.some.inj done

theorem spelling (found : CoreSyntax.Decode.Decoded r pc line ins) (done : terminal ins = some words) :
    line.words = words := by
  obtain ⟨origin,_⟩ := found
  cases call : r.prepared.callAt pc <;> simp only [CoreSyntax.Decode.Resolution,call] at origin
  · rcases origin with direct|⟨_,_,_,_,_,_,_,_,_,rfl⟩
    · exact control direct done
    · contradiction
  · obtain ⟨_,_,_,rfl⟩ := origin
    contradiction

theorem Route.terminal {s : Path o} (r : Route s index item) (done : terminal item.1 = some words) :
    ∃ pc row, s.resolver.decl.body[pc]? = some row ∧ s.code[pc]? = some item.1 ∧
      item.2 = s.placedLine item.1 row ∧
      At (Fields.entry s.prepared.places s.resolver.decl)
        (Fields.steps s.prepared.places o.scope s.resolver.decl s.code) pc index item := by
  cases r with
  | lifetime _ _ _ _ _ _ _ _ _ rel =>
    obtain ⟨op,eq⟩ := rel.op
    rw [eq] at done
    contradiction
  | placed here =>
    cases here with
    | parameter _ _ written => rw [written] at done; contradiction
    | instruction pc orig row hit loc at_ written =>
      rcases written with rfl|⟨_,rfl⟩
      · have orig_ := take_action done rfl
        exact ⟨pc,row,loc,by rw [←orig_]; exact hit,by rw [←orig_]; rfl,at_⟩
      · contradiction

/-- Identify the exact resolver PC and body row whose terminal
    instruction appears in a successful checked or rechecked graph.
    Its source tokens distinguish ordinary refusal from a fault. -/
theorem finished {o : Admission.Origin} {i : Nat} (accepted : o.Produces p concrete checked)
    (member : q ∈ checked.procs) (present : q.code[i]? = some ins) (done : terminal ins = some words) :
    ∃ s : Path o, o.Frame q s.candidate ∧ ∃ (pc : Nat) (row : Line),
      s.resolver.decl.body[pc]? = some row ∧ s.code[pc]? = some ins ∧
      row.words = words ∧ q.decl.body[i]? = some (s.placedLine ins row) ∧
      At (Fields.entry s.prepared.places s.resolver.decl)
        (Fields.steps s.prepared.places o.scope s.resolver.decl s.code) pc i (pair ins (s.placedLine ins row)) := by
  obtain ⟨s,frame,prior,line,_,let_,route,r,same⟩ := issued accepted member present
  have eq := take_read done same
  subst prior
  have t : terminal (pair ins line).1 = some words := by simpa [pair,same_action done] using done
  obtain ⟨pc,row,source,action_,ordered,at_⟩ := route.terminal t
  have old : s.code[pc]? = some ins := by simpa [pair,same_action done] using action_
  obtain ⟨_,used,decoded⟩ := (Resolution.code_result s.resolver s.resolved).2 pc ins old
  have placed : line = s.placedLine ins row := by
    simpa [pair,same_action done] using ordered
  subst line
  cases Option.some.inj (used.symm.trans source)
  exact ⟨s,frame,pc,row,source,old,spelling ((CoreSyntax.Decode.instruction_iff _).mp decoded) done,let_,at_⟩

end ViveProofs.Diagnostics.Sites
