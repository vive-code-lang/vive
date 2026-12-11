-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Binding.Values
import ViveProofs.CoreSyntax.Policy.Children.Implicit

/-! Declared formals are the source of implicit operands. Moving
    an argument to private storage preserves its binding name.
    Expanding a leading exclusive child ends this prefix. -/
namespace ViveProofs.CoreSyntax.Policy.Binding
open Vive.Core
open Result (bind_ok)

def formal (s : Slot) := (s.binding.map FormalBinding.name).getD s.name
def offered (d : Proc) := d.args.map formal

def Available (names : List String) (d : Proc) :=
  ValueInputs.bindings d = [] ∨ ValueInputs.bindings d = names

theorem offered_of (h : offered d = names) : Available names d := by
  unfold Available ValueInputs.bindings
  split
  · exact .inr h
  · exact .inl rfl

private theorem staged_args (run : StagedResults.expand d = .ok out) : out.args = d.args := by
  simp only [StagedResults.expand,pure_bind] at run
  repeat' first | split at run | contradiction | obtain ⟨_,_,run⟩ := bind_ok run
  all_goals cases run; rfl

private theorem value_args (ok : ValueInputs.expand d = .ok out) : out.args = d.args := by
  obtain ⟨first,base,ok⟩ := bind_ok ok
  have head := staged_args base
  simp only [pure_bind] at ok
  split at ok
  · cases Except.ok.inj ok
    exact head
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  obtain ⟨⟨_,_⟩,_,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  exact head

theorem expanded_names (ok : Admission.expandInput false d = .ok out) (normal : d.byteMap = none) : offered out = offered d := by
  simp only [Admission.expandInput,Admission.initialFrame,Bool.false_eq_true,if_false,normal] at ok
  have same := value_args (Result.of_mapError ok)
  unfold offered
  rw [same,List.map_map]
  rfl

theorem entering {o : Admission.Origin} (s : Diagnostics.Sites.Path o) :
    ValueInputs.bindings s.matched = ValueInputs.bindings s.input := by
  have first := congrArg ValueInputs.bindings (Admission.dispatch_frame s.dispatch)
  have next := congrArg ValueInputs.bindings (Admission.matched_frame s.match_).1.header
  exact next.trans first

end ViveProofs.CoreSyntax.Policy.Binding
