-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Resolution

/-! Numeric control positions in a resolved body. Both fields of a
    step have a destination in the array, even if the operation removes
    one of the continuations in the subsequent slot analysis. -/
namespace ViveProofs.ControlFlow

open Vive.Core Check

def Within (n : Nat) : Instr → Prop
  | .jump k => k < n
  | .step _ y z => y < n ∧ z < n
  | _ => True

theorem Within.le (h : Within n ins) (size : n ≤ m) : Within m ins := by
  cases ins <;> simp [Within] at * <;> omega

theorem Within.successors (h : Within n ins) : ∀ k ∈ ins.successors, k < n := by
  cases ins <;> simp_all [Within,Instr.successors,Instr.edges]

structure Graph (code : Array Instr) : Prop where
  entry : 0 < code.size
  edges : ∀ ins ∈ code, Within code.size ins

theorem Graph.get (h : Graph code) (pc : Nat) (hi : pc < code.size) : Within code.size code[pc]! := by
  rw [getElem!_pos code pc hi]
  exact h.edges _ (Array.getElem_mem hi)

structure Labelled (d : Proc) : Prop where
  entry : 0 < d.body.size
  labels : ∀ item ∈ d.labels, item.2 < d.body.size

private def Valid (n : Nat) (r : Result Nat) := ∀ k, r = .ok k → k < n

private theorem continuation (edge : Continuation) (lookup : ∀ name, Valid n (label name)) (fall : Valid n next) :
    Result.Ensures (Within n) (edge.resolve op label next) := by
  unfold Valid at lookup fall
  cases edge <;> simp only [Continuation.resolve] <;> (try split) <;>
    simp only [Bool.false_eq_true,if_true,if_false,Result.ensures_bind,Result.ensures_pure,Within] <;>
    intros <;> constructor <;> first | exact fall _ (by assumption) | exact lookup _ _ (by assumption)

private def label (table : Std.HashMap String Nat) (name why : String) : Result Nat :=
  match table[name]? with
  | some i => .ok i
  | none => .error why

private def next (size pc : Nat) (why : String) : Result Nat :=
  if pc+1 < size then pure (pc+1) else throw why

theorem instruction (positions : ∀ (name : String) k, table[name]? = some k → k < n) (size : sourceSize ≤ n)
    (ok : resolveLine p d table sourceSize pc line call = .ok ins) : Within n ins := by
  have hit (name why) : Valid n (label table name why) := by
    intro k found
    unfold label at found
    split at found <;> try contradiction
    cases Except.ok.inj found
    apply positions
    assumption
  have fall (why) : Valid n (next sourceSize pc why) := by
    intro k found
    unfold next at found
    split at found <;> try contradiction
    cases Except.ok.inj found
    omega
  have cont (edge op) (why : String → String) (err) :=
    continuation (op := op) edge (fun name => hit name (why name)) (fall err)
  have built : Result.Ensures (Within n) (resolveLine p d table sourceSize pc line call) := by
    unfold resolveLine
    simp only [bind_pure]
    repeat' first
      | exact cont _ _ _ _
      | exact hit _ _ _ (by assumption)
      | apply And.intro
      | apply Result.ensures_bind.mpr
      | apply (Result.ensures_pure _).mpr
      | exact True.intro
      | intro _
      | split
  unfold Result.Ensures at built
  exact built _ ok

private theorem expanded (d : Proc) (inside : Labelled d) :
    Labelled (expandRefusals d) ∧ d.body.size ≤ (expandRefusals d).body.size := by
  unfold expandRefusals
  simp only [pure_bind]
  split
  · cases h : d.body.findIdx? (·.words == ["return","err"]) with
    | none =>
      refine ⟨⟨?_,?_⟩,?_⟩ <;> simp [Id.run,h]
      exact fun a b mem => Nat.lt_succ_of_lt (inside.labels (a,b) mem)
    | some k =>
      obtain ⟨range,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp h
      refine ⟨⟨?_,?_⟩,?_⟩ <;> simp [Id.run,h,range,inside.entry]
      exact fun a b mem => inside.labels (a,b) mem
  · exact ⟨inside,Nat.le_refl _⟩

private theorem scopes (d : Proc) : (ValueInputs.bodyScope d).labels = d.labels := by
  unfold ValueInputs.bodyScope
  split <;> rfl

private def index (xs : List (String × Nat)) :=
  xs.foldr (fun (name,pc) table => table.insert name pc) ({} : Std.HashMap String Nat)

private theorem index_bound {name : String} (labels : List (String × Nat)) (inside : ∀ x ∈ labels, x.2 < n)
    (found : (index labels)[name]? = some k) : k < n := by
  induction labels with
  | nil => simp [index] at found
  | cons head tail ih =>
    obtain ⟨a,b⟩ := head
    change ((index tail).insert a b)[name]? = some k at found
    rw [Std.HashMap.getElem?_insert] at found
    split at found
    · have same := Option.some.inj found
      subst k
      exact inside (a,b) List.mem_cons_self
    · exact ih (List.forall_mem_cons.mp inside).2 found

private theorem underlying (r : Admission.Resolution) (ok : r.instruction pc line = .ok ins) :
    Diagnostics.Resolution.operand r pc line = .ok ins := by
  unfold Admission.Resolution.instruction at ok
  obtain ⟨v,read,done⟩ := Result.bind_ok ok
  split at done <;> try contradiction
  cases Except.ok.inj done
  change (Diagnostics.Resolution.operand r pc line).mapError _ = .ok _ at read
  cases h : Diagnostics.Resolution.operand r pc line <;> simp_all [Except.mapError]

/-- Label integrity on the prepared body suffices for all PC fields
    emitted by the actual resolver. Fallthrough uses the size before
    expansion of an implicit refusal block. -/
theorem resolution (ready : Labelled prepared.decl)
    (done : (Admission.resolution p scope prepared).code = .ok code) : Graph code := by
  let r := Admission.resolution p scope prepared
  obtain ⟨aligned,read⟩ := Diagnostics.Resolution.code_result r done
  obtain ⟨inputs,size⟩ := expanded prepared.decl ready
  have body : code.size = (expandRefusals prepared.decl).body.size := aligned
  have positions (name : String) k (found : r.labels[name]? = some k) : k < code.size := by
    change (index (ValueInputs.bodyScope r.decl).labels)[name]? = some k at found
    rw [scopes] at found
    rw [body]
    exact index_bound _ inputs.labels found
  refine ⟨by rw [body]; exact inputs.entry,?_⟩
  intro ins member
  obtain ⟨i,here⟩ := Array.mem_iff_getElem?.mp member
  obtain ⟨line,_,origin⟩ := read i ins here
  exact instruction positions (by rw [body]; exact size) (underlying _ origin)

/-- Each instruction has a source location, and every retained label
    names one of those positions. -/
structure Aligned (decl : Proc) (code : Array Instr) : Prop extends Graph code where
  width : decl.body.size = code.size
  labelled : Labelled decl

theorem resolution_aligned (ready : Labelled prepared.decl)
    (done : (Admission.resolution p scope prepared).code = .ok code) :
    Aligned (Admission.resolution p scope prepared).decl code := by
  have shape := resolution ready done
  have width := (Diagnostics.Resolution.code_result _ done).1.symm
  have labels := (expanded _ ready).1
  exact ⟨shape,width,⟨labels.entry,labels.labels⟩⟩

end ViveProofs.ControlFlow
