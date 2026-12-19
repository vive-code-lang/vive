-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.SlotCounts
import Vive.Core.Typing.Environment
import Vive.Core.Typing.Records
import Vive.Core.ValueInputs

/-! Sharing a scalar actual requires read-only forwarding. Views with disjoint
    ranges can still share an auxiliary bank. -/
namespace Vive.Core.Typing

attribute [local instance] decideDistinct

abbrev Input := String × Nat
abbrev Shared := Std.HashSet Input

def repeated : Instr → List Input
  | .step (.call n _ xs _) .. =>
    if xs.Nodup then [] else withRepeatedSlots 0 xs fun shared =>
      Analysis.Indexed.filterMap xs fun j i => if shared i then some (n,j) else none
  | _ => []

theorem repeated_call (entry : key ∈ repeated (.step (.call name ts args ws) y z)) :
    ∃ i j, (i,j) ∈ args.zipIdx ∧ 1 < args.count i ∧ key = (name,j) := by
  simp only [repeated] at entry
  split at entry <;> try contradiction
  obtain ⟨⟨i,j⟩,pos,eq⟩ := List.mem_filterMap.mp entry
  simp [repeatedSlots] at eq
  exact ⟨i,j,pos,eq.1,eq.2.symm⟩

def forwards (pos : Nat) : Instr → List Input
  | .step (.call n _ args _) .. =>
    Analysis.Indexed.filterMap args fun j i => if i == pos then some (n,j) else none
  | _ => []

private def keepsBank (i : Nat) : Op → Prop
  | .bank (.save j _) | .bank (.restore _ j) => i ≠ j
  | .bank .cleanup => False
  | .move a b => i ≠ a ∧ i ≠ b
  | _ => True

private instance : Decidable (keepsBank i op) := by unfold keepsBank; split <;> infer_instance

abbrev readOrForward (role : IR.Role) := role matches .read | .address | .actual

def Keeps (q : Proc) (pos : Nat) (ty : Ty) : Instr → Prop
  | .step op .. =>
    if ty.isView then keepsBank pos op else
      ((op matches .bank .cleanup) → ValueInputs.retained q pos) ∧
      ∀ v ∈ (operands op).1, v.2 = pos → readOrForward v.1
  | _ => True

instance : Decidable (Keeps q pos ty ins) := by unfold Keeps; split <;> infer_instance

def ProviderKeeps (q : Proc) (pos : Nat) (s : Slot) : Prop :=
  match q.nativeLeaf with
  | some (.linked w) => if s.ty.isView then pos ∉ w.byteBankWrites else pos ∈ w.readOnly
  | some _ => s.ty.isView ∨ (s.live ∧ q.liveOnExit true s ∧ q.liveOnExit false s)
  | none => s.ty.isView ∨ (s.live ∧ (s.ty.isScalar ∨ (s.ty matches .var _)))

instance : Decidable (ProviderKeeps q n s) := by unfold ProviderKeeps; split <;> infer_instance

private abbrev BodyKeeps (q : CheckedProc) (active : String → Nat → Bool) (inputs : Shared) (key : Input) (s : Slot) :=
  ∀ site ∈ q.code.toList.zipIdx, active key.1 site.2 →
    Keeps q.decl key.2 s.ty site.1 ∧ (∀ child ∈ forwards key.2 site.1, child ∈ inputs)

def Retains (p : Checked) (active : String → Nat → Bool) (inputs : Shared) : Prop :=
  ∀ key ∈ inputs.toList, Found (p.findProc? key.1) fun q => Found q.decl.args[key.2]? fun s =>
    ProviderKeeps q.decl key.2 s ∧ BodyKeeps q active inputs key s

/-- A forwarding edge needs the target's permission. Cleanup may
    touch every input bank. Other writes name their operand directly. -/
private def affected (inputs : Shared) (width : Nat) : Instr → List Nat
  | .step op .. =>
    let indirect := match op with
      | .call name _ args _ =>
        Analysis.Indexed.filterMap args fun j i => if i ≥ width || inputs.contains (name,j) then none else some i
      | .bank .cleanup => List.range width
      | _ => []
    indirect ++ (operands op).1.filterMap fun (role,i) => if i ≥ width || readOrForward role then none else some i
  | _ => []

private theorem unaffected (quiet : i ∉ affected inputs width ins) (bound : i < width) (plain : ty.isView = false) :
    Keeps d i ty ins ∧ ∀ child ∈ forwards i ins, child ∈ inputs := by
  cases ins <;> try solve | simp [Keeps,forwards]
  rename_i op y n
  simp only [affected,List.mem_append,not_or] at quiet
  simp only [Keeps,plain,Bool.false_eq_true,↓reduceIte]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro cleanup
    split at cleanup <;> first | contradiction | exact (quiet.1 (List.mem_range.mpr bound)).elim
  · rintro ⟨role,j⟩ mem rfl
    by_cases kept : readOrForward role
    · exact kept
    exact (quiet.2 (List.mem_filterMap.mpr ⟨(role,j),mem,by simp [kept,show j < width from bound]⟩)).elim
  unfold forwards
  split <;> try solve | simp
  rename_i name ts args ws yes no eq
  cases eq
  rintro key mem
  obtain ⟨⟨a,j⟩,at_,hit⟩ := List.mem_filterMap.mp mem
  by_cases same : a = i <;> simp [same] at hit
  subst key
  by_cases yes : inputs.contains (name,j)
  · exact Std.HashSet.mem_iff_contains.mpr yes
  exact (quiet.1 (List.mem_filterMap.mpr ⟨(a,j),at_,by simp [bound,same,yes]⟩)).elim

/-- Force only the argument array and effect set. A thunk returning this
    reader would mark all captured frames for atomic reference counting.
    Views and possible writes still require checking each active site. -/
private structure Reader where
  permits : Input → Bool

private def retained (active : String → Nat → Bool) (inputs : Shared) (q : CheckedProc) : Reader :=
  let args := deferredIndex fun _ => q.decl.args.toArray
  let edits := deferredIndex fun _ => Std.HashSet.ofList (q.code.toList.flatMap (affected inputs args.get.size))
  let masks := deferredIndex fun _ => q.decl.withExitMasks args.get.size Prod.mk
  letI (i : Nat) (s : Slot) : Decidable (ProviderKeeps q.decl i s) := by
    unfold ProviderKeeps
    split
    · infer_instance
    · change Decidable (s.ty.isView ∨ (s.live ∧ masks.get.1 s.name ∧ masks.get.2 s.name))
      infer_instance
    · infer_instance
  ⟨fun key => args.get[key.2]?.any fun s => decide (ProviderKeeps q.decl key.2 s) &&
    ((!s.ty.isView && !edits.get.contains key.2) || decide (BodyKeeps q active inputs key s))⟩

private theorem retained_iff : (retained active inputs q).permits key ↔ Found q.decl.args[key.2]? fun s =>
    ProviderKeeps q.decl key.2 s ∧ BodyKeeps q active inputs key s := by
  simp only [retained,deferredIndex,Thunk.get,List.getElem?_toArray]
  cases h : q.decl.args[key.2]? <;> simp [Found,Std.HashSet.contains_ofList]
  intro _ plain quiet ins pc mem _
  have bound := (List.getElem?_eq_some_iff.mp h).1
  have safe := quiet ins (by simpa using List.fst_mem_of_mem_zipIdx mem)
  simpa only [Prod.forall] using unaffected (d := q.decl) safe bound plain

instance : Decidable (Retains p active inputs) := by
  by_cases one : inputs.size ≤ 1
  · unfold Retains BodyKeeps; infer_instance
  let read := p.indexByName (retained active inputs)
  apply decidable_of_iff (∀ key ∈ inputs.toList, read[key.1]?.any (·.permits key))
  apply forall_congr'; intro key
  apply forall_congr'; intro _
  simp only [read,p.indexByName_eq]
  cases p.findProc? key.1 <;> simp [Found,retained_iff]

end Vive.Core.Typing
