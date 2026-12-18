-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Selection.Instruction

/-! VC-007/012/015. Method resolution is a relation on the rows published
    for a requested name. Priority is global across contributing packages.
    An exact tuple consumes every type argument. A receiver passes the tail,
    a default keeps the request, and a family passes its constructor arguments.

    The executable selector may break ties by order. Only ties at the
    highest applicable priority need to agree for package order independence. -/

namespace ViveProofs.Packages.Resolution
open Vive.Core Vive.Compiler Vive.Compiler.Correspondence

/-- Select from among the higher-priority candidates whenever one exists. -/
def Prefer (higher lower : α → Prop) (x : α) : Prop :=
  higher x ∨ ((∀ y, ¬ higher y) ∧ lower x)

/-- One of the published rows for the requested name supplies a target. -/
def Candidate (methods : MethodTable) (r : ProcInstance) (find : ProcedureBindings → Option α)
    (build : α → ProcInstance) (impl : ProcInstance) : Prop :=
  ∃ row, (r.name, row) ∈ methods ∧ ∃ value, find row = some value ∧ build value = impl

def Plain (methods : MethodTable) (r impl : ProcInstance) : Prop :=
  (∀ row, (r.name, row) ∉ methods) ∧ impl = r

def Exact (methods : MethodTable) (r : ProcInstance) : ProcInstance → Prop :=
  Candidate methods r (·.targets.lookup r.types) fun n => ⟨n, []⟩

def Receiver (methods : MethodTable) (r : ProcInstance) : ProcInstance → Prop :=
  Candidate methods r (·.receiverTarget? r.types) fun n => ⟨n, r.types.tail⟩

def Default (methods : MethodTable) (r impl : ProcInstance) : Prop :=
  (∃ row, (r.name, row) ∈ methods ∧ row.hasDefault) ∧ impl = r

def Family (methods : MethodTable) (r : ProcInstance) : ProcInstance → Prop :=
  Candidate methods r (·.familyTarget? r.types) fun (n, types) => ⟨n, types⟩

/-- Receiver and family bindings apply the selected worker at its own
    type arguments. Its exact bindings have priority over its default. -/
def Forward (methods : MethodTable) (selected : ProcInstance → Prop) (i : ProcInstance) :=
  ∃ w, selected w ∧ Prefer (Exact methods w) (· = w) i

/-- Plain calls keep their instance. For a named method, specify all the
    candidates at the highest applicable priority, without picking a row. -/
def Resolves (methods : MethodTable) (r : ProcInstance) : ProcInstance → Prop :=
  Prefer (Plain methods r) (Prefer (Exact methods r)
    (Prefer (Forward methods (Receiver methods r)) (Prefer (Default methods r) (Forward methods (Family methods r)))))

/-- Multiple packages can publish the same winner, as in a diamond import. -/
def Coherent (methods : MethodTable) (r : ProcInstance) : Prop :=
  ∀ a b, Resolves methods r a → Resolves methods r b → a = b

private def Represents (out : Option α) (candidates : α → Prop) : Prop :=
  match out with
  | none => ∀ x, ¬ candidates x
  | some x => candidates x

private theorem Represents.prefer (h : Represents a p) (l : Represents b q) :
    Represents (a <|> b) (Prefer p q) := by
  cases a with
  | some x => exact Or.inl h
  | none =>
    cases b with
    | some x => exact Or.inr ⟨h, l⟩
    | none => exact fun x hx => hx.elim (h x) (fun v => l x v.2)

private theorem Represents.when {q : α → Prop} (rest : Represents b q) (test : Bool) (requested : α)
    (applies : test = true ↔ p) :
    Represents (if test then some requested else b) (Prefer (fun x => p ∧ x = requested) q) := by
  have h : Represents (if test then some requested else none) (fun x => p ∧ x = requested) := by
    split
    · rename_i hit
      exact ⟨applies.mp hit, rfl⟩
    · rename_i miss
      exact fun _ v => miss (applies.mpr v.1)
  have pick := h.prefer rest
  cases test <;> exact pick

private def bindings (methods : MethodTable) (name : String) : List ProcedureBindings :=
  methods.filterMap fun (n, b) => if n == name then some b else none

private theorem mem_bindings : row ∈ bindings methods name ↔ (name, row) ∈ methods := by
  simp [bindings, List.mem_filterMap]

private theorem first (methods : MethodTable) (r : ProcInstance) (find : ProcedureBindings → Option α)
    (build : α → ProcInstance) :
    Represents (((bindings methods r.name).findSome? find).map build) (Candidate methods r find build) := by
  cases h : (bindings methods r.name).findSome? find with
  | none =>
    rintro x ⟨b, inside, v, hit, _⟩
    rw [List.findSome?_eq_none_iff.mp h _ (mem_bindings.mpr inside)] at hit
    contradiction
  | some v =>
    obtain ⟨b, inside, found⟩ := List.exists_of_findSome?_eq_some h
    exact ⟨b, mem_bindings.mp inside, v, found, rfl⟩

private def entered (methods : MethodTable) (w : ProcInstance) :=
  match methods.findSome? (fun (n,b) => if w.name == n then b.targets.lookup w.types else none) with
  | some name => ProcInstance.mk name []
  | none => w

private theorem applied (methods : MethodTable) (w : ProcInstance) :
    Prefer (Exact methods w) (· = w) (entered methods w) := by
  unfold entered
  split
  · rename_i name found
    obtain ⟨⟨n,row⟩,mem,value⟩ := List.exists_of_findSome?_eq_some found
    change (if w.name == n then row.targets.lookup w.types else none) = some name at value
    split at value
    · rename_i same
      exact .inl ⟨row,by rwa [eq_of_beq same],name,value,rfl⟩
    contradiction
  · rename_i miss
    right
    refine ⟨?_,rfl⟩
    rintro _ ⟨row,mem,n,hit,_⟩
    have fail := List.findSome?_eq_none_iff.mp miss _ mem
    simp [hit] at fail

private theorem Represents.forward {build : α → ProcInstance} {out : Option α}
    (h : Represents (out.map build) p) (methods : MethodTable) :
    Represents (out.map fun x => entered methods (build x)) (Forward methods p) := by
  cases out
  · exact fun i ⟨w,hits,_⟩ => h w hits
  · exact ⟨_,h,applied methods _⟩

private theorem selected (methods : MethodTable) (r : ProcInstance) :
    Represents (Selection.choose methods r) (Resolves methods r) := by
  let rows := bindings methods r.name
  have plain : rows.isEmpty = true ↔ ∀ row, (r.name, row) ∉ methods := by
    simp only [rows, List.isEmpty_iff, List.eq_nil_iff_forall_not_mem, mem_bindings]
  have fallback : rows.any (·.hasDefault) = true ↔ ∃ row, (r.name, row) ∈ methods ∧ row.hasDefault := by
    simp only [rows, List.any_eq_true, mem_bindings]
  have exact_ := first methods r (·.targets.lookup r.types) fun n => ⟨n, []⟩
  have receiver := first methods r (·.receiverTarget? r.types) fun n => ⟨n, r.types.tail⟩
  have family := first methods r (·.familyTarget? r.types) fun (n, ts) => ⟨n, ts⟩
  exact (exact_.prefer ((receiver.forward methods).prefer ((family.forward methods).when _ r fallback))).when _ r plain

theorem choose_sound (chosen : Selection.choose methods r = some i) : Resolves methods r i := by
  have h := selected methods r
  rwa [chosen] at h

theorem choose_none_iff : Selection.choose methods r = none ↔ ∀ i, ¬ Resolves methods r i := by
  have h := selected methods r
  cases hit : Selection.choose methods r <;> rw [hit] at h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨(fun bad => by cases bad), fun absent => (absent _ h).elim⟩

theorem choose_iff (unique : Coherent methods r) :
    Selection.choose methods r = some i ↔ Resolves methods r i := by
  refine ⟨choose_sound, fun h => ?_⟩
  cases pick : Selection.choose methods r with
  | none => exact (choose_none_iff.mp pick i h).elim
  | some j => rw [unique j i (choose_sound pick) h]

/-- For forwarded workers only exact offers at the forwarded types matter. -/
structure SameOffers (methods other : MethodTable) (r : ProcInstance) : Prop where
  rows : ∀ row, (r.name,row) ∈ methods ↔ (r.name,row) ∈ other
  workers : ∀ w, Receiver methods r w ∨ Family methods r w → Exact methods w = Exact other w

theorem SameOffers.of_rows (same : ∀ row, row ∈ methods ↔ row ∈ other) : SameOffers methods other r := by
  refine ⟨fun row => same (_,row),fun w _ => ?_⟩
  funext i
  simp only [Exact,Candidate,same]

private theorem forwarded (eq : p = q) (step : ∀ w, p w → Exact methods w = Exact other w) :
    Forward methods p = Forward other q := by
  subst q
  funext i
  apply propext
  constructor <;> rintro ⟨w,hit,choice⟩ <;> exact ⟨w,hit,by simpa only [step w hit] using choice⟩

theorem resolves_congr (same : SameOffers methods other r) :
    Resolves methods r i ↔ Resolves other r i := by
  have receiver : Receiver methods r = Receiver other r := by
    funext w; simp only [Receiver,Candidate,same.rows]
  have family : Family methods r = Family other r := by
    funext w; simp only [Family,Candidate,same.rows]
  unfold Resolves
  rw [forwarded receiver (fun w h => same.workers w (.inl h)),
      forwarded family (fun w h => same.workers w (.inr h))]
  simp only [Prefer,Plain,Exact,Default,Candidate,same.rows]

theorem choose_congr (same : SameOffers methods other r)
    (unique : Coherent methods r) : Selection.choose methods r = Selection.choose other r := by
  cases right : Selection.choose other r with
  | none =>
    exact choose_none_iff.mpr fun i h => choose_none_iff.mp right i ((resolves_congr same).mp h)
  | some i =>
    exact (choose_iff unique).mpr ((resolves_congr same).mpr (choose_sound right))

/-- This includes permutations and repetitions of package units. Coherence
    concerns one request, including its type arguments. -/
theorem packages_congr (same : ∀ unit, unit ∈ units ↔ unit ∈ others)
    (unique : Coherent (Selection.packages units).bindings r) :
    Selection.choose (Selection.packages units).bindings r =
      Selection.choose (Selection.packages others).bindings r := by
  apply choose_congr _ unique
  apply SameOffers.of_rows
  intro row
  simp only [Selection.packages, List.mem_flatMap, same]

end ViveProofs.Packages.Resolution
