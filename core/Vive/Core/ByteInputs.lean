-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.WrittenSlots
import Vive.Core.FormalPlan.Rows

namespace Vive.Core.ByteInputs
open FormalPlan (Edge Rows Rules Summaries accepted prune index_lookup)

/-- Private workers may copy a retained byte view or typed slice descriptor.
    Both copies name the original storage. -/
abbrev Plan := FormalPlan.Plan

def contains (plan : Plan) (name : String) (i : Nat) : Bool :=
  (plan.lookup name).any (·.contains i)

def input (s : Slot) :=
  s.live && s.origins.isNone && s.ty.octetCarrier.isLoanDescriptor

def inputAt (proc : CheckedProc) (s : Slot) (i : Nat) :=
  input s && (match proc.decl.nativeLeaf with
    | some (.linked w) => w.retained.contains i
    | some (.region .edit) => false
    | _ => true)

/-- A descriptor can be copied while its bytes change. Each call
    contributes every receiving position, even for repeated actuals. -/
@[inline] private def scanAs (target : String → List Ty → α) (rows : FormalPlan.Uses α) : Instr → FormalPlan.Uses α
  | .step (.call name ts args _) .. => FormalPlan.forward (target name ts) (fun _ => false) rows args
  | .step op .. => FormalPlan.applyWrites rows (Range.writtenSlots true op)
  | _ => rows

private abbrev scan := scanAs fun name _ => name

def initial (q : CheckedProc) : FormalPlan.Uses α :=
  q.decl.args.toArray.mapIdx fun i s => if inputAt q s i then some [] else none

/-- Keep the type tuple for each forwarded descriptor in a generic body. -/
def bodyUses (target : String → List Ty → α) (q : CheckedProc) : FormalPlan.Uses α :=
  q.code.foldl (scanAs target) (initial q)

def rules (q : CheckedProc) : Rules :=
  if q.decl.args.any input then Analysis.Indexed.entries (q.code.foldl scan (initial q)) id else []

def prepare (p : Checked) : Summaries := p.procs.map fun proc => (proc.decl.name,rules proc)

abbrev Index := FormalPlan.Index
abbrev index := FormalPlan.index

def build (p : Checked) : Plan := FormalPlan.solve (prepare p)

private theorem closed (p : Checked) : build p = [] ∨ prune (prepare p) (build p) = build p :=
  FormalPlan.closed (prepare p)

private theorem lookup_procs (procs : List CheckedProc) (row : CheckedProc → List Nat) (name : String) :
    ((procs.map fun proc => (proc.decl.name,row proc)).lookup name) =
      (procs.find? (·.decl.name == name)).map row := by
  induction procs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons,List.lookup_cons,List.find?_cons,BEq.comm (a := name)]
    cases a.decl.name == name <;> simp [ih]

open FormalPlan.Rows (Ready)

variable {p : Edge → Prop} {i : Nat}

def Allows (p : Edge → Prop) (i : Nat) : Instr → Prop
  | .step (.call name _ args _) .. => ∀ j, args[j]? = some i → p (name,j)
  | .step op .. => Range.preservesSlot i op
  | _ => True

private theorem scanned (xs : Rows) (ins : Instr) :
    Ready p (scan xs ins) i ↔ Ready p xs i ∧ Allows p i ins := by
  unfold scan scanAs
  split
  · rename_i name ts args ws y n
    rw [Rows.forwarded]
    simp [Allows]
  · rename_i op y n ordinary
    rw [Allows.eq_2 _ _ _ _ _ ordinary]
    exact Rows.written _ _
  · rw [Allows.eq_3] <;> first | assumption | simp

private theorem eligible (q : CheckedProc) :
    Ready p (initial q) i ↔ ∃ s, q.decl.args[i]? = some s ∧ inputAt q s i := by
  unfold Ready initial
  simp only [Array.getElem?_mapIdx,List.getElem?_toArray]
  cases q.decl.args[i]? <;> simp [and_assoc]

/-- A selected slot is an eligible descriptor and every instruction
    preserves it when the indicated callee positions are available. -/
theorem conditions (q : CheckedProc) :
    (∃ vs, (i,vs) ∈ rules q ∧ ∀ k ∈ vs, p k) ↔ (∃ s, q.decl.args[i]? = some s ∧ inputAt q s i) ∧
      ∀ ins ∈ q.code.toList, Allows p i ins := by
  unfold rules
  split
  · rw [Rows.listed,←Array.foldl_toList,Rows.process scan (Allows p i) scanned,eligible]
  · rename_i no
    have empty : ¬∃ s, q.decl.args[i]? = some s ∧ inputAt q s i := by
      rintro ⟨s,hit,ok⟩
      exact no (List.any_eq_true.mpr ⟨s,List.mem_of_getElem? hit,(Bool.and_eq_true_iff.mp ok).1⟩)
    simp [empty]

abbrev Admitted (plan : Plan) := Allows (fun k => contains plan k.1 k.2)

private theorem accepted_valid (selected : i ∈ FormalPlan.accepted (contains plan) (rules proc)) :
    (∃ s, proc.decl.args[i]? = some s ∧ inputAt proc s i) ∧
    ∀ ins ∈ proc.code.toList, Admitted plan i ins := by
  obtain ⟨⟨j,deps⟩,member,eq⟩ := List.mem_map.mp selected
  change j = i at eq; subst j
  obtain ⟨rule,ok⟩ := List.mem_filter.mp member
  let p : Edge → Prop := fun k => contains plan k.1 k.2
  exact (conditions (p := p) proc).mp ⟨deps,rule,List.all_eq_true.mp ok⟩

theorem validated (p : Checked) : ∀ {name j proc}, contains (build p) name j = true →
    p.procs.find? (·.decl.name == name) = some proc →
    (∃ s, proc.decl.args[j]? = some s ∧ inputAt proc s j) ∧
    ∀ ins ∈ proc.code.toList, Admitted (build p) j ins := by
  intro name j proc admitted found
  rcases closed p with empty | fixed
  · simp [contains,empty,List.lookup] at admitted
  · have checked : contains (prune (prepare p) (build p)) name j = true := by rwa [fixed]
    apply accepted_valid
    change j ∈ accepted (fun k i => ((build p).lookup k).any (·.contains i)) (rules proc)
    simpa [contains,prune,prepare,List.map_map,Function.comp_def,index_lookup,lookup_procs,found,
      List.contains_iff_mem] using checked

/-- A scalar occupies no position in the retained descriptor plan. -/
theorem excludes_scalar {p : Checked} (found : p.procs.find? (·.decl.name == name) = some proc)
    (arg : proc.decl.args[i]? = some slot) (scalar : slot.ty.isScalar) :
    i ∉ (index (build p)).getD name [] := by
  intro hit
  rw [Std.HashMap.getD_eq_getD_getElem?, FormalPlan.index_lookup] at hit
  have m : contains (build p) name i := by
    unfold contains
    cases g : (build p).lookup name <;> simp_all
  obtain ⟨s,read,ok⟩ := (validated p m found).1
  cases Option.some.inj (read.symm.trans arg)
  unfold Ty.isScalar at scalar
  split at scalar <;> simp_all [inputAt,input,Ty.isLoanDescriptor,Ty.octetCarrier,Ty.byteCarrier,Ty.isByteView]

end Vive.Core.ByteInputs
