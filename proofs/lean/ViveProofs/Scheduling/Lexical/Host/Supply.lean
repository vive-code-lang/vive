-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.HostEntry.Binding
import Vive.Compiler.Correspondence.Lexical.Borrowed.Carriers

namespace ViveProofs.Scheduling.Lexical.Host
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical.Borrowed (Actual Actuals Formal Formals)
open ViveProofs.HostEntry (Binding)

/-- Interpret a host argument at its source parameter. New byte
    descriptors refer to the next available external region. -/
def supply (start : Nat) : Formal → HostInput → Option (Actual × Array ByteArray)
  | .word, .word w => some (.word w, #[])
  | .view _ .words, .span xs => some (.view (.words xs), #[])
  | .view _ .bytes, .bytes xs | .view _ .mutableBytes, .mutbytes xs =>
    some (.view (.bytes ⟨start,0,xs.size⟩), #[xs])
  | _, _ => none

def supplyAll : Nat → Formals → List HostInput → Option (Actuals × Array ByteArray)
  | _, [], [] => some ([],#[])
  | k, f::fs, x::xs => do
    let (a,head) ← supply k f x
    let (args,tail) ← supplyAll (k+head.size) fs xs
    return (a::args,head++tail)
  | _, _, _ => none

theorem supply_binding {formal : Formal} (ok : supply k formal x = some (a,bs)) :
    Binding records formal.type x k a.encode bs ∧ formal.carrier = a.carrier := by
  unfold supply at ok
  split at ok <;> cases ok <;> exact ⟨by constructor,rfl⟩

private theorem of_binding (bound : Binding rs ty x k v bs) {formal : Formal} (ok : formal.type = ty) :
    ∃ a, supply k formal x = some (a,bs) ∧ v = a.encode := by
  cases formal with
  | word =>
    cases ok
    cases bound
    · exact ⟨_,rfl,rfl⟩
    · contradiction
  | view _ kind =>
    cases kind <;> cases ok <;> cases bound <;> first | contradiction | exact ⟨_,rfl,rfl⟩

theorem binding_iff {formal : Formal} :
    Binding rs formal.type x k v bs ↔ ∃ a, supply k formal x = some (a,bs) ∧ v = a.encode :=
  ⟨fun b => of_binding b rfl, fun ⟨_,given,same⟩ => same ▸ (supply_binding given).1⟩

theorem supplyAll_carriers (ok : supplyAll k fs xs = some (args,bs)) :
    fs.map Formal.carrier = args.map Actual.carrier := by
  induction fs generalizing k xs args bs with
  | nil => cases xs <;> cases ok; rfl
  | cons f fs ih =>
    cases xs with
    | nil => cases ok
    | cons x xs =>
      cases h : supply k f x with
      | none => simp [supplyAll,h] at ok
      | some p =>
        obtain ⟨v,head⟩ := p
        cases t : supplyAll (k+head.size) fs xs with
        | none => simp [supplyAll,h,t] at ok
        | some out =>
          obtain ⟨args,rest⟩ := out
          simp [supplyAll,h,t] at ok
          rw [←ok.1]; simp [ih t,(supply_binding (records := []) h).2]

end ViveProofs.Scheduling.Lexical.Host
