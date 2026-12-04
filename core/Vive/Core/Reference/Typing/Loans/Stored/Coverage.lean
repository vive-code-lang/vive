-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Stored.Rules
import Vive.Core.Reference.Typing.Loans.Stored.Parameters

/-! A nominal family identifies carrier slots. The proof needs the
    transfer rule in workers returning named readers or handling
    those slots; other workers can be traversed without it. -/
namespace Vive.Core.Reference.Typed.Loans.Stored
open Typing
open FrameOccupancy.Composition (Inputs layout plain)

def Uses (names : List String) (d : Proc) := ∃ slot ∈ d.slots, tracks names slot.ty
instance : Decidable (Uses names d) := by unfold Uses; infer_instance

def Needs (names : List String) (d : Proc) := NamedResult d ∨ Uses names d
instance : Decidable (Needs names d) := by unfold Needs; infer_instance

theorem uses {p : Checked} {d : Proc} {i : Nat} (mark : tracks names ((env p d plan).ty i)) : Uses names d := by
  simp only [Env.ty,Env.slot,env,List.getElem?_toArray] at mark
  cases hit : d.slots[i]? <;> rw [hit] at mark
  · contradiction
  exact ⟨_,List.mem_of_getElem? hit,mark⟩

theorem Needs.empty (h : Needs [] d) : NamedResult d := by
  obtain named | ⟨_,_,bad⟩ := h
  · exact named
  rw [tracks_empty] at bad
  contradiction

def Sites (names : List String) (p : Checked) (root : String) (n : Notes) (q : CheckedProc) :=
  ∀ {pc op y z}, Reached p root n q pc → q.code[pc]? = some (.step op y z) →
    ∀ {policy s m out}, runOp policy s m op = .ok out → Step names (env p q.decl n.plan) op

def Valid (names : List String) (p : Checked) (root : String) (n : Notes) := ∀ q, Needs names q.decl → Sites names p root n q

def Instruction (names : List String) (g : Env) : Instr → Prop
  | .step op .. => Step names g op
  | _ => True

instance : Decidable (Instruction names g ins) := by unfold Instruction; split <;> infer_instance

def Body (names : List String) (p : Checked) (q : CheckedProc) :=
  ∀ ins ∈ q.code.toList, Instruction names (env p q.decl {}) ins

instance : Decidable (Body names p q) := by unfold Body; infer_instance

def Code (names : List String) (p : Checked) := ∀ q ∈ p.procs, Needs names q.decl → Body names p q
instance : Decidable (Code names p) := by unfold Code; infer_instance

theorem Body.sites (all : Body names p q) : Sites names p root n q := by
  intro pc op y z _ hit _ _ _ _ _
  exact all _ (List.mem_of_getElem? (i:=pc) (by simpa using hit))

theorem Code.valid (all : Code names p) (typed : WellTyped p root n) : Valid names p root n :=
  fun q needed _ _ _ _ reach hit => (all q (Typing.reachable_typed typed reach).1 needed).sites reach hit

/-- A root with no live input from the selected family obtains
    its first payload by construction during the execution. -/
def NoInput (names : List String) (d : Proc) := ∀ slot ∈ d.args, tracks names slot.ty → slot.live = false
instance : Decidable (NoInput names d) := by unfold NoInput; infer_instance

theorem NoInput.bound [Resources] (no : NoInput names d) (inputs : Inputs rs d args) : Bound names d args args := by
  intro i dst formal mark _ _ _ _ _ value held
  have state := inputs.present i dst formal
  rw [←CallInventory.value_eq_join,held,no dst (List.mem_of_getElem? formal) mark] at state
  contradiction

/-- Single-anchor records whose layout can store a reader. Inspect
    nested fields as well as the direct members of a variant. -/
def candidates (p : Checked) :=
  (p.records.filter fun r => r.anchor.isSome && !plain p.records (layout p.records (.named r.name (r.params.map Ty.var)))).map Record.name

def family (p : Checked) := if DirectCode p then [] else candidates p

def Covered (p : Checked) (q : CheckedProc) := DirectCode p ∨ (Code (candidates p) p ∧ NoInput (candidates p) q.decl)
instance : Decidable (Covered p q) := by unfold Covered; infer_instance

theorem Covered.selected (h : Covered p q) : Code (family p) p ∧ NoInput (family p) q.decl := by
  unfold family
  split
  · rename_i direct
    constructor
    · intro q mem needed ins site
      have op := direct q mem needed.empty ins site
      cases ins <;> first | exact True.intro | exact Step.empty op
    intro _ _ bad
    rw [tracks_empty] at bad
    contradiction
  rename_i other
  exact h.resolve_left other

theorem Covered.valid (h : Covered p q) (typed : WellTyped p root n) : Valid (family p) p root n := h.selected.1.valid typed

theorem Covered.input [Resources] (h : Covered p q) (inputs : Inputs p.records q.decl args) :
    Bound (family p) q.decl args args := h.selected.2.bound inputs

end Vive.Core.Reference.Typed.Loans.Stored
