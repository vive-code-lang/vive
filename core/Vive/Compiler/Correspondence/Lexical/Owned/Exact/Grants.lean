-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Body.Reader

/-! Each input loan retains its place in the reply. At a return or
failure, look up the current value of that formal's grant by its
authored binding site. A helper's post-call updates have already been
installed there. The remaining cleanup handles the caller's owners. -/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Marked

def loans (src : Expression.Source) (frame : Body.Interface) :=
  frame.params.filter (fun p => Marked.physical src.types p.ty && (p.mode == .view || p.mode == .edit))

def loanSlots (src : Expression.Source) (frame : Body.Interface) := (loans src frame).map (·.slot)

private def current (g : Surface.SiteMap Body.Grant) (p : Body.Parameter) : Option Binding := do
  let value ← g[p.token.toSite.key]?
  if value.ty = p.ty ∧ value.borrowed = (p.mode == .view) then return ⟨p.slot,value.value⟩ else none

def granted (rs : List Body.Parameter) (values : Surface.SiteMap Body.Grant) :=
  rs.mapM (current values)

theorem granted_value (result : granted ps values = some bs) (member : p ∈ ps) :
    ∃ g, values[p.token.toSite.key]? = some g ∧ g.ty = p.ty ∧ g.borrowed = (p.mode == .view) ∧
      Binding.mk p.slot g.value ∈ bs := by
  induction ps generalizing bs with
  | nil => contradiction
  | cons role ps ih =>
    cases slot : current values role with
    | none => simp [granted,slot] at result
    | some b =>
      cases rest : granted ps values with
      | none => simp [granted] at rest; simp [granted,slot,rest] at result
      | some tail =>
        have eq : bs = b :: tail := by
          unfold granted at rest result
          simpa [slot,rest] using result.symm
        rw [eq]
        rcases List.mem_cons.mp member with yes | more
        · cases yes
          unfold current at slot
          cases src : values[p.token.toSite.key]? <;> simp [src] at slot
          obtain ⟨⟨ty,borrowed⟩,rfl⟩ := slot
          exact ⟨_,rfl,ty,borrowed,List.mem_cons_self ..⟩
        · obtain ⟨g,here,ty,borrowed,active⟩ := ih rest more
          exact ⟨g,here,ty,borrowed,.tail _ active⟩

private def returnGrants (rs : List Binding) : Protocol → Protocol
  | .returns b values => .returns b (rs ++ values)
  | .call target args next => .call target args fun b => returnGrants rs (next b)
  | .test t next => .test t fun b => returnGrants rs (next b)
  | other => other

def withGrants (roles : List Body.Parameter) (ports : Ports) (i : Nat) : Body.Script → Protocol
  | .enroll _ next => withGrants roles ports i next
  | .phase p _ xs round => .enter xs fun layout => withGrants roles p 0 (round layout)
  | .unsupported why => .unsupported why
  | .stop (.enter _ values next) _ => .enter values next
  | .stop (.again values) _ => .again values
  | .stop done grants =>
    match granted roles grants with
    | none => .unsupported "missing live grant at lexical return"
    | some rs => returnGrants rs (done.protocol ports i)
  | .call n args next => .call n args fun b => withGrants roles ports (i+1) (next b)
  | .test t next => .test t fun b => withGrants roles ports i (next b)

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
