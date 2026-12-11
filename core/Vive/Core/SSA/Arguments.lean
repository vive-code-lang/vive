-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.IR

namespace Vive.Core.SSA

private abbrev successor? (ins : Core.Instr) (exit : Exit) :=
  ((successors ins).find? (·.2 == exit)).map Prod.fst

/-- Select one eligible exit without constructing the full successor list. -/
private def target? (ins : Core.Instr) (exit : Exit) : Option Nat :=
  match ins with
  | .jump pc => if exit == .success then some pc else none
  | .step op yes no => match exit with
    | .success => some yes
    | .refusal => if op.canTakeFailure then some no else none
    | .preflight => preflight? ins
  | _ => none

@[csimp] private theorem successor_eq : successor? = target? := by
  funext ins exit
  cases ins with
  | step op yes no =>
    unfold successor? successors target?
    cases exit <;> simp only [Core.Instr.edges] <;>
      cases preflight? (.step op yes no) <;> cases op.canTakeFailure <;> rfl
  | jump _ | ret _ | fault => cases exit <;> rfl

private def Graph.edgeParameters (g : Graph) (edge : Edge) : List Parameter := Id.run do
  let dst ← match edge with
    | .entry => pure 0
    | .from pc exit =>
      let some ins := g.frame[pc]? | return []
      let some target := successor? ins exit | return []
      pure target
  let params := g.parametersAt dst
  if let first :: _ := params then
    if !first.edges.contains edge then return []
  return params

def Graph.edgeArguments (g : Graph) (edge : Edge) : List (Value × Value) :=
  (g.edgeParameters edge).map fun p => (p.value,p.onEdge edge)

/-- Read one parameter without materializing the simultaneous assignment. -/
def Graph.edgeArgument? (g : Graph) (edge : Edge) (key : Value) : Option Value :=
  ((g.edgeParameters edge).find? fun p => key == p.value).map (·.onEdge edge)

theorem Graph.edgeArgument_eq_lookup (g : Graph) (edge : Edge) (key : Value) :
    g.edgeArgument? edge key = (g.edgeArguments edge).lookup key := by
  unfold edgeArgument? edgeArguments
  induction g.edgeParameters edge with
  | nil => rfl
  | cons p tail ih =>
    simp only [List.find?_cons,List.map_cons,List.lookup_cons]
    cases key == p.value <;> first | rfl | exact ih

abbrev Environment := Std.HashMap Value UInt64

def Environment.read (env : Environment) : Value → Option UInt64
  | .literal n => some n
  | .vacant | .boolean _ => none
  | v => env[v]?

private def assign (env : Environment) (dst : Value) : Option UInt64 → Environment
  | some n => env.insert dst n
  | none => env.erase dst

/-- A block receives all its arguments from the predecessor's snapshot. A
    cycle of parameter assignments therefore needs no sequential interpretation. -/
def assignArguments (before : Environment) (moves : List (Value × Value)) : Environment :=
  moves.foldr (fun (dst,src) out => assign out dst (before.read src)) before

@[inline] def Graph.enter (g : Graph) (edge : Edge) (before : Environment) :=
  assignArguments before (g.edgeArguments edge)

/-- Skip already coalesced destinations and read the remaining sources
    under their retained SSA names, always in the predecessor's snapshot. -/
def Graph.enterWith (g : Graph) (edge : Edge) (before : Environment)
    (coalesced : Value → Bool) (resolve : Value → Value) :=
  assignArguments before ((g.edgeArguments edge).filterMap fun (dst,src) =>
    if coalesced dst then none else some (dst,resolve src))

@[inline] private def enterParameters (g : Graph) (edge : Edge) (before : Environment)
    (coalesced : Value → Bool) (resolve : Value → Value) :=
  (g.edgeParameters edge).foldr (fun p out =>
    if coalesced p.value then out else assign out p.value (before.read (resolve (p.onEdge edge)))) before

@[csimp] private theorem enterWith_eq : Graph.enterWith = enterParameters := by
  funext g edge before coalesced resolve
  unfold Graph.enterWith enterParameters Graph.edgeArguments assignArguments
  rw [List.foldr_filterMap,List.foldr_map]
  congr 1
  funext p out
  dsimp only
  cases coalesced p.value <;> rfl

@[inline] private def enterAll (g : Graph) (edge : Edge) (before : Environment) :=
  enterParameters g edge before (fun _ => false) id

@[csimp] private theorem enter_eq : Graph.enter = enterAll := by
  funext g edge before
  unfold Graph.enter enterAll enterParameters Graph.edgeArguments assignArguments
  rw [List.foldr_map]
  rfl

/-- Looking up any destination after a parallel transfer gives the value
    of its source *before* the transfer, including cyclic loop arguments. -/
theorem assignArguments_read (before : Environment) (moves : List (Value × Value)) (v : Value) :
    (assignArguments before moves)[v]? =
      (moves.lookup v).elim before[v]? (Environment.read before) := by
  induction moves with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨dst,src⟩ := pair
    change (assign (assignArguments before rest) dst (before.read src))[v]? = _
    by_cases h : dst = v
    · subst dst
      cases found : before.read src <;> simp [assign, List.lookup, found]
    · have dv := beq_eq_false_iff_ne.mpr h
      have vd := beq_eq_false_iff_ne.mpr (Ne.symm h)
      cases found : before.read src <;>
        simp [assign, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_erase, List.lookup, found, dv, vd, ih]

end Vive.Core.SSA
