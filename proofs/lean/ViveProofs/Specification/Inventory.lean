-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Inventory

/-! The declaration-ordered runtime roots of the compiler's coverage query.
    A batch records the exact certificate returned by the individual reader
    for every name in that list. A failed batch reports the individual error
    after the longest successfully certified prefix. -/

namespace ViveProofs.Specification.Inventory
open Vive.Core Vive.Compiler

def names (p : Checked) (owned : CheckedProc → Bool) : List String :=
  (Coverage.inventoryEntries p owned).map (·.decl.name)

/-- Methods and imported native leaves have no local runtime body. Open
    generics can contribute concrete instances through the selected roots. -/
def Eligible (p : Checked) (owned : CheckedProc → Bool) (q : CheckedProc) : Prop :=
  q ∈ p.procs ∧ owned q ∧ q.decl.nativeLeaf = none ∧ q.decl.isMethod = false ∧ q.decl.params = []

theorem mem_entries : q ∈ Coverage.inventoryEntries p owned ↔ Eligible p owned q := by
  simp [Coverage.inventoryEntries, Eligible, Typing.body, and_assoc]

theorem mem_names : root ∈ names p owned ↔ ∃ q, Eligible p owned q ∧ q.decl.name = root := by
  simp [names, mem_entries]

theorem names_unique (h : (p.procs.map (·.decl.name)).Nodup) : (names p owned).Nodup :=
  List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) h

abbrev Query (W : String → Type) := (root : String) → Result (W root)

/-- An individual witness includes the equation identifying its reader. -/
abbrev Success (read : Query W) (root : String) := {v : W root // read root = .ok v}

structure Witnesses (read : Query W) (roots : List String) where
  get : (root : String) → root ∈ roots → Success read root

variable {W : String → Type} {read : Query W}

private def Witnesses.cons (head : Success read name) (tail : Witnesses read rest) :
    Witnesses read (name :: rest) :=
  ⟨fun root member =>
    if h : name = root then h ▸ head
    else tail.get root ((List.mem_cons.mp member).resolve_left (Ne.symm h))⟩

def collect (read : Query W) : (roots : List String) → Result (Witnesses read roots)
  | [] => .ok ⟨fun _ mem => by simp at mem⟩
  | name :: rest =>
    match h : read name with
    | .error why => .error why
    | .ok v => (collect read rest).map (Witnesses.cons ⟨v,h⟩)

/-- A root returns this error after every root before it succeeded. -/
inductive FirstError (read : Query W) (why : String) : List String → Prop
  | head (e : read root = .error why) : FirstError read why (root :: rest)
  | tail (ok : (read root).isOk) (e : FirstError read why rest) : FirstError read why (root :: rest)

theorem firstError_cons : FirstError read why (n :: ns) ↔
    read n = .error why ∨ (read n).isOk ∧ FirstError read why ns := by
  constructor
  · intro h
    cases h with
    | head e => exact Or.inl e
    | tail ok e => exact Or.inr ⟨ok,e⟩
  · rintro (e | ⟨ok,e⟩)
    · exact .head e
    · exact .tail ok e

theorem FirstError.prefix (h : FirstError read why roots) :
    ∃ prior root later, roots = prior ++ root :: later ∧
      (∀ n ∈ prior, (read n).isOk) ∧ read root = .error why := by
  induction h with
  | head e => exact ⟨[],_,_,rfl,by simp,e⟩
  | @tail n rest ok e ih =>
    obtain ⟨prior,root,later,rfl,all,bad⟩ := ih
    refine ⟨n :: prior, root, later, rfl, ?_, bad⟩
    simpa using And.intro ok all

private theorem map_ok (fn : α → β) (x : Result α) : (x.map fn).isOk = x.isOk := by
  cases x <;> rfl

private theorem map_failure (fn : α → β) (x : Result α) :
    x.map fn = .error why ↔ x = .error why := by
  cases x <;> simp [Except.map]

theorem collect_iff (read : Query W) (roots : List String) :
    (collect read roots).isOk ↔ ∀ root ∈ roots, (read root).isOk := by
  induction roots with
  | nil => simp [collect, Except.isOk, Except.toBool]
  | cons n ns ih =>
    rw [collect]
    split
    · rename_i reason h
      simp [h, Except.isOk, Except.toBool]
    · rename_i v h
      rw [map_ok, ih]
      simp [h, Except.isOk, Except.toBool]

theorem collect_failure (read : Query W) (roots : List String) :
    collect read roots = .error why ↔ FirstError read why roots := by
  induction roots with
  | nil =>
    constructor
    · simp [collect]
    · intro h; cases h
  | cons n ns ih =>
    rw [collect, firstError_cons]
    split
    · rename_i reason h
      simp [h, Except.isOk, Except.toBool]
    · rename_i v h
      rw [map_failure, ih]
      simp [h, Except.isOk, Except.toBool]

/-- The per-name reader, the graph it starts from, and the scope of its
    inventory. Each frontend chooses its scope from its source inputs. -/
structure Request (α : Type) (W : String → Type) where
  admission : Result α
  program : α → Checked
  owned : α → CheckedProc → Bool
  read : Query W

variable {req : Request α W}

def Request.roots (req : Request α W) (input : α) : List String :=
  names (req.program input) (req.owned input)

/-- Every claimed root belongs to this exact compiler invocation. -/
structure Certificate (req : Request α W) where
  input : α
  admitted : req.admission = .ok input
  witnesses : Witnesses req.read (req.roots input)

def Certificate.roots (c : Certificate req) := req.roots c.input

def Certificate.get (c : Certificate req) (n : String) (h : n ∈ c.roots) : W n :=
  (c.witnesses.get n h).val

theorem Certificate.reader (c : Certificate req) (n : String) (h : n ∈ c.roots) :
    req.read n = .ok (c.get n h) :=
  (c.witnesses.get n h).property

theorem Certificate.eligible (c : Certificate req) : n ∈ c.roots ↔
    ∃ q, Eligible (req.program c.input) (req.owned c.input) q ∧ q.decl.name = n := mem_names

/-- The procedure list sent to `entries` for the `--entries` query is the
    list from which this certificate's names are taken. -/
theorem Certificate.inventory (c : Certificate req) (e : Coverage.Evidence) :
    let program := req.program c.input
    let owned := req.owned c.input
    let procs := Coverage.inventoryEntries program owned
    Coverage.inventory program owned e = Coverage.entries program procs e true ∧
      c.roots = procs.map (·.decl.name) := ⟨rfl,rfl⟩

/-- The procedures read back from the JSON report are exactly the roots
    of this certificate, including order and multiplicity. -/
theorem Certificate.reported (c : Certificate req)
    (done : Coverage.inventory (req.program c.input) (req.owned c.input) evidence = .ok output) :
    Coverage.procedures? output = some c.roots := Coverage.inventory_names done

theorem Certificate.reported_eligible (c : Certificate req)
    (done : Coverage.inventory (req.program c.input) (req.owned c.input) evidence = .ok output) :
    label ∈ (Coverage.labels? output).getD [] ↔
      ∃ q, Eligible (req.program c.input) (req.owned c.input) q ∧ Coverage.Label.ofProc q = label := by
  rw [Coverage.entries_labels done]
  simp [mem_entries]

/-- Each reported label yields an individual witness with its reader equation. -/
def Certificate.getReported (c : Certificate req)
    (done : Coverage.inventory (req.program c.input) (req.owned c.input) evidence = .ok output)
    (name : String) (member : name ∈ (Coverage.procedures? output).getD []) : Success req.read name :=
  c.witnesses.get name (by rw [c.reported done] at member; exact member)

def validate (req : Request α W) : Result (Certificate req) :=
  match h : req.admission with
  | .error why => .error why
  | .ok p => (collect req.read (req.roots p)).map (fun c => ⟨p,h,c⟩)

theorem admission_error (e : req.admission = .error why) : validate req = .error why := by
  unfold validate
  split <;> simp_all

theorem all_names (h : req.admission = .ok p) :
    (validate req).isOk ↔ ∀ n ∈ req.roots p, (req.read n).isOk := by
  unfold validate
  split <;> simp_all [map_ok, collect_iff]

theorem all_bodies (h : req.admission = .ok p) :
    (validate req).isOk ↔ ∀ q, Eligible (req.program p) (req.owned p) q → (req.read q.decl.name).isOk := by
  rw [all_names h]
  constructor
  · intro all q eligible
    exact all _ (mem_names.mpr ⟨q,eligible,rfl⟩)
  · intro all n mem
    obtain ⟨q,eligible,rfl⟩ := mem_names.mp mem
    exact all q eligible

theorem no_bodies (h : req.admission = .ok p) (empty : req.roots p = []) :
    (validate req).isOk := by
  simp [all_names h, empty]

theorem first_failure (h : req.admission = .ok p) :
    validate req = .error why ↔ FirstError req.read why (req.roots p) := by
  unfold validate
  split <;> simp_all [map_failure, collect_failure]


/-- Build a root reader from the admitted graph. Its equality covers both
    successes and errors for all requested names. -/
abbrev Prepare (req : Request α W) :=
  (input : α) → req.admission = .ok input → {fn : Query W // fn = req.read}

private def gather (ready : {fn : Query W // fn = read}) (roots : List String) :
    Result (Witnesses read roots) :=
  ready.property ▸ collect ready.val roots

private theorem gather_eq (ready : {fn : Query W // fn = read}) :
    gather ready roots = collect read roots := by
  obtain ⟨fn,rfl⟩ := ready
  rfl

def validatePrepared (req : Request α W) (prepare : Prepare req) : Result (Certificate req) :=
  match h : req.admission with
  | .error why => .error why
  | .ok input =>
    (gather (prepare input h) (req.roots input)).map (fun w => ⟨input,h,w⟩)

theorem validatePrepared_eq (req : Request α W) (prepare : Prepare req) :
    validatePrepared req prepare = validate req := by
  unfold validatePrepared validate
  split <;> simp [gather_eq]

/-- Use a prepared query whose result agrees with the direct reader. -/
def validateAs (req : Request α W) (fn : Query W) (same : fn = req.read) : Result (Certificate req) :=
  validatePrepared req fun _ _ => ⟨fn,same⟩

theorem validateAs_eq (req : Request α W) (fn : Query W) (h : fn = req.read) :
    validateAs req fn h = validate req :=
  validatePrepared_eq _ _

end ViveProofs.Specification.Inventory
