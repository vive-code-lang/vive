-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Specialization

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

/-- Plain calls keep their instance. For a named method, specify all the
    candidates at the highest applicable priority, without picking a row. -/
def Resolves (methods : MethodTable) (r : ProcInstance) : ProcInstance → Prop :=
  Prefer (Plain methods r) (Prefer (Exact methods r)
    (Prefer (Receiver methods r) (Prefer (Default methods r) (Family methods r))))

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
  exact (exact_.prefer (receiver.prefer (family.when _ r fallback))).when _ r plain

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

/-- Only the set of rows published for this name can affect its candidates.
    Reordering them, repeating a dependency, or adding unrelated methods
    preserves the declarative judgment even in the presence of ambiguity. -/
theorem resolves_congr (same : ∀ row, (r.name, row) ∈ methods ↔ (r.name, row) ∈ other) :
    Resolves methods r i ↔ Resolves other r i := by
  simp only [Resolves, Prefer, Plain, Exact, Receiver, Default, Family, Candidate, same]

theorem choose_congr (same : ∀ row, (r.name, row) ∈ methods ↔ (r.name, row) ∈ other)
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
  intro row
  simp only [Selection.packages, List.mem_flatMap, same]

/-- The linked symbol decodes to the instance the checked linker accepted
    for the original request, including its method bounds. -/
def Dispatch (methods : MethodTable) (linked : Checked) (named : Selection.Names)
    (request : ProcInstance) (symbol : String) : Prop :=
  ∃ impl, Resolves methods request impl ∧ linked.selectMethod request = .ok impl ∧
    Selection.instanceOf named symbol = some impl

/-- Two successful validations may allocate different symbol names. A
    coherent request resolves to the same typed worker in both graphs. -/
theorem Dispatch.same_instance (first : Dispatch methods linked named r symbol)
    (second : Dispatch other linked' named' r symbol')
    (same : ∀ row, (r.name, row) ∈ methods ↔ (r.name, row) ∈ other)
    (unique : Coherent methods r) :
    Selection.instanceOf named symbol = Selection.instanceOf named' symbol' := by
  obtain ⟨i, hi, _, h⟩ := first
  obtain ⟨j, hj, _, h'⟩ := second
  rw [h, h', unique i j hi ((resolves_congr same).mpr hj)]

theorem call (cert : Selection.Validation src linked graph named root)
    (o : Selection.Original cert.context i raw a)
    (site : Alignment.Site cert.meaning graph cert.forward.names a b pc j)
    (hit : raw.code[pc]? = some (.step (.call n ts args ws) y z)) :
    let request := ProcInstance.ofCall n ts (raw.decl.params.zip i.types)
    ∃ symbol l r, Dispatch src.bindings linked named request symbol ∧
      symbol ∈ cert.forward.names ∧ b.code[Alignment.head b j]? = some (.step (.call symbol [] args ws) l r) := by
  obtain ⟨impl, symbol, l, r, chosen, checked, instance_, inside, code, _⟩ := cert.call o site hit
  exact ⟨symbol, l, r,⟨impl, choose_sound chosen, checked, instance_⟩, inside, code⟩

theorem callback (cert : Selection.Validation src linked graph named root)
    (o : Selection.Original cert.context i raw a)
    (body : Alignment.Body cert.meaning graph cert.forward.names a b)
    (hit : raw.decl.callback = some (n, ts)) :
    let request := ProcInstance.ofCall n ts (raw.decl.params.zip i.types)
    ∃ symbol, Dispatch src.bindings linked named request symbol ∧
      symbol ∈ cert.forward.names ∧ b.decl.callback = some (symbol, []) := by
  obtain ⟨impl, symbol, chosen, checked, instance_, rest⟩ := cert.callback o body hit
  exact ⟨symbol,⟨impl, choose_sound chosen, checked, instance_⟩, rest⟩

end ViveProofs.Packages.Resolution
