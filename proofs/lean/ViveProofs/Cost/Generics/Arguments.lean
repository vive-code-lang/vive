-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Arguments
import ViveProofs.Cost.Generics.Parameters

/-! Inference at a source call. Leading type arguments seed the bindings.
    Known actual operands supply constraints in formal order. A discarded result supplies none. A receiver can
    select an exact or family tuple before the ordinary parameter list
    is read. The resolver checks the selected tuple separately. -/
namespace ViveProofs.Cost.Generics.Arguments

open Vive.Core TypeBindings

abbrev Actual := Option (Nat × Option CallWindow)
abbrev Pair := Slot × Actual

def supplied (caller : Proc) (inputs : List Pair) :=
  inputs.filterMap fun (s,v) => v.map fun (i,_) => (s.ty,(Check.slotAt caller i).ty)

def evidence (pairs : List (Ty × Ty)) := traces (pairs.map Prod.fst) (pairs.map Prod.snd)

def observations (worker caller : Proc) (args : List Actual) :=
  evidence (supplied caller (worker.args.zip args))

def issue (worker : String) (bad : Conflict) := diagnostic worker bad.1 bad.2.1 bad.2.2

/-- Recover the slot role at the first conflict from each operand's trace. -/
def report (caller : Proc) (seed : Env) : List Pair → String → String
  | [] => id
  | (_,none) :: rest => report caller seed rest
  | (f,some (i,_)) :: rest =>
    let slot := Check.slotAt caller i
    match read seed (trace f.ty slot.ty) with
    | .ok bs => report caller bs rest
    | .error bad => Check.bindingIssue f slot bad

private def check (name : String) (caller : Proc) (seed : Env) (row : Pair) :=
  match row.2 with
  | some (i,_) =>
    let slot := Check.slotAt caller i
    (collect seed row.1.ty slot.ty).mapError fun bad => Check.bindingIssue row.1 slot bad (issue name bad)
  | none => .ok seed

private theorem supplied_none : supplied caller ((f,none) :: rest) = supplied caller rest := by
  simp [supplied]

private theorem supplied_some : supplied caller ((f,some (i,w)) :: rest) =
    (f.ty,(Check.slotAt caller i).ty) :: supplied caller rest := by
  simp [supplied]

private theorem plus : evidence ((p,t)::pairs) = trace p t ++ evidence pairs := rfl

private theorem checked (rows : List Pair) :
    rows.foldlM (check name caller) seed =
      (read seed (evidence (supplied caller rows))).mapError (report caller seed rows ∘ issue name) := by
  induction rows generalizing seed with
  | nil => rfl
  | cons x rows ih =>
    rcases x with ⟨formal,v⟩
    cases v with
    | none => simp [List.foldlM_cons,check,ih,supplied_none,report,bind,Except.bind]
    | some w =>
      rcases w with ⟨i,window⟩
      rw [List.foldlM_cons,supplied_some,plus,read_append,trace_eq]
      simp only [check,report,trace_eq]
      cases collect seed formal.ty (Check.slotAt caller i).ty with
      | ok bs => exact ih
      | error triple => rcases triple with ⟨n,a,b⟩; rfl

/-- Exact receiver entries take precedence over a nominal family. -/
def preferred? (worker : Proc) (methods : MethodLookup) (spelled : List Ty) (env : Env) : Option (List Ty) := do
  guard worker.interfaceMember.isSome
  let receiver ← env.lookup "Self"
  let table ← methods.lookup worker.name
  if let some (types,_) := table.targets.find? (fun t => t.1.head? == some receiver) then
    return spelled ++ types.drop spelled.length
  let .named n args := receiver | none
  let family ← table.families.lookup n
  return spelled ++ (receiver :: family.types args).drop spelled.length

def choose (worker : Proc) (methods : MethodLookup) (spelled : List Ty) (env : Env) :=
  (preferred? worker methods spelled env).elim (Check.inferredCallTypes worker.sourceName worker.params env) Except.ok

def result (worker : Proc) (methods : MethodLookup) (spelled : List Ty) (es : List Event) (render : String → String) :=
  ((read (worker.params.zip spelled) es).mapError (render ∘ issue worker.sourceName)).bind (choose worker methods spelled)

private theorem next {action : Result α} {left right : α → Result β} (same : ∀ x, left x = right x) :
    (action >>= left) = action.bind right := by rw [funext same]; rfl

theorem reader (worker caller : Proc) (spelled args methods) :
    Check.callTypes worker (.ofProc caller) spelled args methods =
      if (worker.params.drop spelled.length).isEmpty then .ok spelled else
        result worker methods spelled (observations worker caller args)
          (report caller (worker.params.zip spelled) (worker.args.zip args)) := by
  unfold result observations
  rw [←checked]
  simp only [Check.callTypes,Check.argumentBindings,Vive.Analysis.Indexed.foldPairsM_unindexed,
    bind_pure_comp,List.forIn_yield_eq_foldlM,id_map',pure_bind]
  by_cases h : (worker.params.drop spelled.length).isEmpty
  · rw [if_pos h,if_pos h]; rfl
  rw [if_neg h,if_neg h]
  apply next
  intro env
  unfold choose preferred?
  by_cases active : worker.interfaceMember.isSome
  · simp only [active,guard,↓reduceIte,pure_bind]
    cases env.lookup "Self" <;> try rfl
    rename_i recv
    simp only [bind,Option.bind]
    cases methods.lookup worker.name <;> try rfl
    rename_i table
    simp only
    cases table.targets.find? (fun t => t.1.head? == some recv) <;> try rfl
    simp only
    cases recv <;> try rfl
    rename_i n args
    simp only
    cases table.families.lookup n <;> rfl
  · simp [active,guard]; rfl

/-- A written argument binds its parameter before the reader visits
    the actual operands. Both kinds of evidence must agree. -/
def Requested (seed : Env) (es : List Event) (n : String) (t : Ty) :=
  seed.lookup n = some t ∨ Event.parameter n t ∈ es

def Represents (seed : Env) (es : List Event) (env : Env) :=
  ∀ n t, env.lookup n = some t ↔ Requested seed es n t

theorem represents (h : read seed es = .ok out) : Represents seed es out :=
  fun _ _ => read_lookup h

theorem Represents.eq (a : Represents seed es old) (b : Represents seed es new) (n) :
    old.lookup n = new.lookup n := by
  cases e : old.lookup n with
  | some t => exact ((b n t).mpr ((a n t).mp e)).symm
  | none =>
    cases r : new.lookup n with
    | none => rfl
    | some t => have same := (a n t).mpr ((b n t).mp r); rw [e] at same; contradiction

theorem Represents.requests (h : Represents seed es env) : ∃ out, read seed es = .ok out :=
  Covers.read ⟨fun n t hit => (h n t).mpr (.inl hit),fun n t hit => (h n t).mpr (.inr hit)⟩

def Consistent (es : List Event) :=
  ∀ n a b, Event.parameter n a ∈ es → Event.parameter n b ∈ es → a = b

theorem consistent_iff : Consistent es ↔ ∃ env, Represents [] es env := by
  constructor
  · intro h
    cases r : read [] es with
    | ok env => exact ⟨_,represents r⟩
    | error triple =>
      rcases triple with ⟨n,a,b⟩
      obtain ⟨seen,rest,env,e,ok,prev,no⟩ := first_conflict.mp r
      have old : Event.parameter n a ∈ seen := by simpa [Requested] using (represents ok _ _).mp prev
      rw [e] at h
      exact (no (h _ _ _ (List.mem_append_left _ old) (List.mem_append_right _ List.mem_cons_self))).elim
  · rintro ⟨env,ok⟩ n a b ha hb
    exact Option.some.inj (((ok _ _).mpr (.inr ha)).symm.trans ((ok _ _).mpr (.inr hb)))

def Assigned (seed : Env) (req : List Event) : List String → List Ty → Prop
  | [], [] => True
  | n :: ns, t :: ts => Requested seed req n t ∧ Assigned seed req ns ts
  | _, _ => False

theorem inferred (represent : Represents seed es env) :
    Check.inferredCallTypes worker ns env = .ok ts ↔ Assigned seed es ns ts := by
  induction ns generalizing ts with
  | nil => cases ts <;> simp [Check.inferredCallTypes,Assigned,pure,Except.pure]
  | cons n ns ih =>
    unfold Check.inferredCallTypes
    rw [List.mapM_cons]
    cases e : env.lookup n with
    | none =>
      have no (t) : ¬Requested seed es n t := by rw [←represent,e]; simp
      cases ts <;> simp [Assigned,bind,Except.bind,throw,no,e]
    | some head =>
      simp only [e,pure_bind]
      change (do let xs ← Check.inferredCallTypes worker ns env; return head :: xs) = _ ↔ _
      have same (t) : Requested seed es n t ↔ head = t := by rw [←represent,e,Option.some.injEq]
      cases ts <;> cases r : Check.inferredCallTypes worker ns env <;>
        simp [Assigned,same,←ih,r,bind,Except.bind,pure,Except.pure]

def Selected (worker : Proc) (methods : MethodLookup) (spelled : List Ty) (es : List Event) (ts : List Ty) :=
  ∃ env, Represents (worker.params.zip spelled) es env ∧
    (preferred? worker methods spelled env = some ts ∨
      preferred? worker methods spelled env = none ∧ Assigned (worker.params.zip spelled) es worker.params ts)

private theorem chosen (ok : Represents (worker.params.zip spelled) es env) :
    choose worker methods spelled env = .ok ts ↔
      preferred? worker methods spelled env = some ts ∨
      preferred? worker methods spelled env = none ∧ Assigned (worker.params.zip spelled) es worker.params ts := by
  unfold choose
  cases preferred? worker methods spelled env <;> simp [inferred ok]

theorem result_iff : result worker methods spelled es render = .ok ts ↔ Selected worker methods spelled es ts := by
  unfold result
  constructor
  · intro h
    cases r : read (worker.params.zip spelled) es <;> rw [r] at h
    · contradiction
    have ok := represents r
    exact ⟨_,ok,(chosen ok).mp h⟩
  · rintro ⟨env,ok,h⟩
    obtain ⟨out,s⟩ := ok.requests
    have same := represents s
    have preferred : preferred? worker methods spelled out = preferred? worker methods spelled env := by
      unfold preferred?; rw [same.eq ok]
    rw [s]
    rw [←preferred] at h
    exact (chosen same).mpr h

/-- A declarative description of all type argument choices made by
    the actual call elaborator, including interface dispatch. -/
theorem call_iff : Check.callTypes worker (.ofProc caller) spelled args methods = .ok ts ↔
    if (worker.params.drop spelled.length).isEmpty then ts = spelled else
      Selected worker methods spelled (observations worker caller args) ts := by
  rw [reader]
  split
  · simp [eq_comm]
  · exact result_iff

/-- For an ordinary unannotated generic, every parameter has a
    consistent witness among the supplied operands, in formal order. -/
theorem ordinary_iff {worker : Proc} (normal : worker.interfaceMember = none) (generic : worker.params ≠ []) :
    Check.callTypes worker (.ofProc caller) [] args methods = .ok ts ↔
      Consistent (observations worker caller args) ∧ Assigned [] (observations worker caller args) worker.params ts := by
  have no (bs : Env) : preferred? worker methods [] bs = none := by simp [preferred?,normal,guard]
  rw [call_iff,consistent_iff]
  simp [generic,Selected,no,exists_and_right]

/-- An unannotated generic reports the first inconsistent request in
    its argument or result slot before consulting the method table. -/
theorem conflict {worker : Proc} (generic : worker.params ≠ []) (bad : ConflictAt [] (observations worker caller args) n a b) :
    Check.callTypes worker (.ofProc caller) [] args methods =
      .error (report caller [] (worker.args.zip args) (diagnostic worker.sourceName n a b)) := by
  simp [reader,generic,result,first_conflict.mpr bad,issue,Except.mapError,Except.bind]

/-- Binding work in the argument reader before selecting a tuple. -/
theorem checking (worker caller : Proc) (args) (spelled : List Ty := []) :
    let seed := worker.params.zip spelled
    let pairs := supplied caller (worker.args.zip args)
    let ps := pairs.map Prod.fst
    let ts := pairs.map Prod.snd
    spent seed (observations worker caller args) ≤
      volumes ps + volumes ts + budget seed.length (variablesMany ps) (distinctMany seed ps) :=
  bounded_many _ _ _

end ViveProofs.Cost.Generics.Arguments
