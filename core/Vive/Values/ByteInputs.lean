import Vive.Values.RangeFacts

namespace Vive.Values.ByteInputs

/-- Private by-value workers copy the byte-view descriptor, not the memory it
    names. Preserve ordinary pointer passing for all other formals and effects. -/
abbrev Plan := List (String × List Nat)

def contains (plan : Plan) (name : String) (i : Nat) : Bool :=
  (plan.lookup name).any (·.contains i)

private def input (s : Slot) := s.ty.isByteView && s.live && s.loanFrom.isNone

def noWrite (i : Nat) (ok : Bool) (op : Op) :=
  (Range.writtenSlots ok op).any fun changed => !changed.contains i

/-- The byte store changes the storage region. Byte loads write only their
    scalar destination. A forwarded slot needs the callee's same guarantee at
    every matching position, including repeated shared actuals. -/
def retains (plan : Plan) (i : Nat) : Instr → Bool
  | .step (.byteStore ..) .. => true
  | .step (.byteLoad d ..) .. => d != i
  | .step (.call name _ args _) .. =>
    args.zipIdx.all fun (a, j) => a != i || contains plan name j
  | .step op .. => noWrite i true op && noWrite i false op
  | _ => true

private abbrev Edge := String × Nat
private abbrev Rules := List (Nat × List Edge)
private abbrev Summaries := List (String × Rules)

/-- An ordinary instruction is checked once. A forwarding call contributes only
    its matching argument positions to the fixed point. -/
private def localKeeps (i : Nat) : Instr → Bool
  | .step (.call ..) .. => true
  | line => retains [] i line

private def edges (i : Nat) : Instr → List Edge
  | .step (.call name _ args _) .. => args.zipIdx.filterMap fun (a,j) =>
      if a == i then some (name,j) else none
  | _ => []

private def collect (i : Nat) : List Instr → List Edge → Option (List Edge)
  | [], acc => some acc
  | line :: rest, acc =>
    if localKeeps i line then collect i rest (edges i line ++ acc) else none

private def rules (proc : CheckedProc) : Rules :=
  let inputs := proc.decl.args.zipIdx.filterMap fun (s,i) => if input s then some i else none
  if inputs.isEmpty then [] else
    let code := proc.code.toList
    inputs.filterMap fun i => (collect i code []).map (i,·)

private def prepare (p : Checked) : Summaries := p.procs.map fun proc => (proc.decl.name,rules proc)

abbrev Index := Std.HashMap String (List Nat)

def index (plan : Plan) : Index := plan.foldr (fun (name,slots) m => m.insert name slots) {}

private theorem index_lookup (plan : Plan) (name : String) : (index plan)[name]? = plan.lookup name := by
  induction plan with
  | nil => simp [index,List.lookup]
  | cons entry rest ih =>
    rcases entry with ⟨key,slots⟩
    by_cases same : key = name
    · subst key; simp [index,List.lookup]
    · have a : (key == name) = false := by simpa using same
      have b : (name == key) = false := by simpa using Ne.symm same
      simpa [index,List.lookup,Std.HashMap.getElem?_insert,a,b] using ih

private def accepted (has : String → Nat → Bool) (rows : Rules) : List Nat :=
  (rows.filter fun (_,needs) => needs.all fun (name,pos) => has name pos).map (·.1)

private def prune (summaries : Summaries) (plan : Plan) : Plan :=
  let entries := index plan
  summaries.map fun (name,rows) => (name,accepted (fun k i => (entries[k]?).any (·.contains i)) rows)

private def settle (summaries : Summaries) : Nat → Plan → Plan
  | 0, _ => []
  | fuel + 1, plan =>
    let next := prune summaries plan
    if next == plan then plan else settle summaries fuel next

def build (p : Checked) : Plan :=
  let summaries := prepare p
  let first := summaries.map fun (name,rows) => (name,rows.map (·.1))
  let count := (first.map (·.2.length)).sum
  if count = 0 then [] else settle summaries (count + 1) first

private theorem settled {s : Summaries} {n : Nat} {plan : Plan} :
    settle s n plan = [] ∨ prune s (settle s n plan) = settle s n plan := by
  induction n generalizing plan with
  | zero => exact Or.inl rfl
  | succ n ih =>
    simp only [settle]
    split
    next same => exact Or.inr (beq_iff_eq.mp same)
    next => exact ih

private theorem closed (p : Checked) : build p = [] ∨ prune (prepare p) (build p) = build p := by
  dsimp only [build]
  split
  · exact Or.inl rfl
  · exact settled

private theorem lookup_procs (procs : List CheckedProc) (row : CheckedProc → List Nat) (name : String) :
    ((procs.map fun proc => (proc.decl.name,row proc)).lookup name) =
      (procs.find? (·.decl.name == name)).map row := by
  induction procs with
  | nil => rfl
  | cons a rest ih =>
    by_cases eq : a.decl.name = name
    · simp [List.lookup,List.find?,eq]
    · have left : (name == a.decl.name) = false := by simpa using Ne.symm eq
      have right : (a.decl.name == name) = false := by simpa using eq
      simp [List.lookup,List.find?,left,right,ih]

private theorem step_kept (localOk : localKeeps i line = true)
    (calls : ∀ d ∈ edges i line, contains plan d.1 d.2 = true) : retains plan i line = true := by
  cases line with
  | step op yes no =>
    cases op <;> first | exact localOk | skip
    case call name types args windows =>
      apply List.all_eq_true.mpr
      intro pair member
      rcases pair with ⟨a,j⟩
      by_cases same : a = i
      · subst a
        have edge : (name,j) ∈ edges i (.step (.call name types args windows) yes no) :=
          List.mem_filterMap.mpr ⟨(i,j),member,by simp⟩
        simpa using calls (name,j) edge
      · simp [same]
  | jump _ | ret _ | fault => exact localOk

private theorem collect_kept {plan : Plan} {i : Nat} (lines : List Instr) {acc result : List Edge}
    (done : collect i lines acc = some result) (valid : ∀ d ∈ result, contains plan d.1 d.2 = true) :
    (∀ line ∈ lines, retains plan i line = true) ∧ ∀ d ∈ acc, contains plan d.1 d.2 = true := by
  induction lines generalizing acc with
  | nil => simp [collect] at done; subst result; exact ⟨by simp,valid⟩
  | cons line rest ih =>
    simp only [collect] at done
    split at done
    next localOk =>
      obtain ⟨tail,all⟩ := ih done
      exact ⟨List.forall_mem_cons.mpr ⟨step_kept localOk (fun d h => all d (List.mem_append_left _ h)),tail⟩,
        fun d h => all d (List.mem_append_right _ h)⟩
    next => contradiction

private theorem rules_kept {proc : CheckedProc} {i : Nat} (selected : i ∈ accepted (contains plan) (rules proc)) :
    proc.code.all (retains plan i) = true := by
  obtain ⟨⟨j,deps⟩,member,eq⟩ := List.mem_map.mp selected
  change j = i at eq; subst j
  obtain ⟨rule,ok⟩ := List.mem_filter.mp member
  unfold rules at rule
  dsimp only at rule
  split at rule
  · contradiction
  · obtain ⟨k,_,picked⟩ := List.mem_filterMap.mp rule
    cases h : collect k proc.code.toList [] with
    | none => simp [h] at picked
    | some deps' =>
      simp [h] at picked
      obtain ⟨rfl,rfl⟩ := picked
      have checked := (collect_kept proc.code.toList h (List.all_eq_true.mp ok)).1
      rw [← Array.all_toList]
      exact List.all_eq_true.mpr checked

theorem validated (p : Checked) : ∀ {name j proc}, contains (build p) name j = true →
    p.procs.find? (·.decl.name == name) = some proc → proc.code.all (retains (build p) j) = true := by
  intro name j proc admitted found
  rcases closed p with empty | fixed
  · simp [contains,empty,List.lookup] at admitted
  · have checked : contains (prune (prepare p) (build p)) name j = true := by rwa [fixed]
    apply rules_kept
    change j ∈ accepted (fun k i => ((build p).lookup k).any (·.contains i)) (rules proc)
    simpa [contains,prune,prepare,List.map_map,Function.comp_def,index_lookup,lookup_procs,found,
      List.contains_iff_mem] using checked

end Vive.Values.ByteInputs
