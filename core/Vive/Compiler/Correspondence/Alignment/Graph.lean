-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Membership.Decide
import Vive.Analysis.Reachable.Certify
import Vive.Analysis.Reachable.QueryProof
import Vive.Core.CallFrame.Edges
import Vive.Compiler.Correspondence.Link.Pairs
import Vive.Compiler.Correspondence.ProviderEquality

/-! Check reachable pairs of instructions. Specialization can insert
    unconditional jumps and remove dead blocks or unreachable refusals. -/
namespace Vive.Compiler.Correspondence.Alignment
open Core Analysis.Reachable

def skip (q : CheckedProc) : Nat → Nat → Nat
  | 0,pc => pc
  | k+1,pc => match q.code[pc]? with
    | some (.jump dst) => skip q k dst
    | _ => pc

def head (q : CheckedProc) (pc : Nat) := skip q q.code.size pc

/-- Keep the refusal edge for missing or native callees. A local call
    without a window needs a refusal PC in both bodies to return false. -/
def refusal (left right : Checked) : Op → Bool
  | .call n _ _ [] => (left.findProc? n).all fun a =>
    a.decl.nativeLeaf.isSome || (right.findProc? n).all fun b =>
      b.decl.nativeLeaf.isSome || (a.code.any (· matches .ret false) && b.code.any (· matches .ret false))
  | op => CallFrame.canRefuse op

private def branches (left right : Checked) (op : Op) (y n y' n' : Nat) :=
  if (y = n ∧ y' = n') ∨ refusal left right op = false then [(y,y')]
  else [(y,y'),(n,n')]

def edges (left right : Checked) (a b : CheckedProc) (pc : Nat × Nat) :
    Result (List (Nat × Nat)) := do
  let error := fun _ => s!"{a.decl.name} PC {pc.1}/{pc.2}: specialized operations or outcomes differ"
  match a.code[pc.1]? with
  | some (.jump dst) => return [(dst,pc.2)]
  | some (.step op yes no) =>
    let some (.step other y z) := b.code[head b pc.2]? | throw (error ())
    unless op = other ∧ a.priorityGroupsAt pc.1 = b.priorityGroupsAt (head b pc.2) do throw (error ())
    return branches left right op yes no y z
  | some instr =>
    unless b.code[head b pc.2]? = some instr ∧
      (instr = .fault → a.priorityGroupsAt pc.1 = b.priorityGroupsAt (head b pc.2)) do throw (error ())
    return []
  | none => throw (error ())

theorem edges_congr {a : CheckedProc} {pc : Nat × Nat} (flags : ∀ op y z, a.code[pc.1]? = some (.step op y z) → refusal p q op = refusal p' q' op) :
    edges p q a b pc = edges p' q' a b pc := by
  unfold edges
  cases hit : a.code[pc.1]? with
  | none => rfl
  | some ins =>
    cases ins <;> try rfl
    have same := flags _ _ _ hit
    simp only [branches, same]

abbrev Point (p q : Checked) (a b : CheckedProc) (i j : Nat) :=
  Reach [(0,0)] (edges p q a b) (i,j)

abbrev Header (names : List String) (a b : CheckedProc) :=
  Link.SameFrame a.decl b.decl ∧ a.decl.nativeLeaf = b.decl.nativeLeaf ∧
    Link.SameBoundary id a.decl b.decl ∧ (∀ cb ∈ a.decl.callback, cb.1 ∈ names) ∧
    Link.Closed a.code names

structure Body (p q : Checked) (names : List String) (a b : CheckedProc) : Prop where
  header : Header names a b
  visit : a.decl.nativeLeaf = none → ∀ i j, Point p q a b i j → ∃ more, edges p q a b (i,j) = .ok more

def checkBody (p q : Checked) (names : List String) [DecidablePred (· ∈ names)] (a b : CheckedProc) :
    Result (PLift (Body p q names a b)) := do
  if same : Header names a b then
    if foreign : a.decl.nativeLeaf.isSome then
      return ⟨⟨same,fun h => by simp [h] at foreign⟩⟩
    let transitions ← certifyFromRoots [(0,0)] (edges p q a b)
    return ⟨⟨same,fun _ _ _ reached => transitions.down reached⟩⟩
  else throw s!"{a.decl.name}: frame, provider contract, or set of callees differs"

abbrev Covered (p q : Checked) (names : List String) (n : String) :=
  Link.Paired p q n n (Body p q names)

private def checkAll (p q : Checked) (names : List String) :
    Result (PLift (∀ n ∈ names, Covered p q names n)) :=
  let members := Analysis.indexedMembers names.length names
  letI := Analysis.decideMembers members
  Link.checkPairs p q names (checkBody p q names) fun n => s!"missing instantiated definition '{n}'"

structure Certificate (left right : Checked) (root : String) where
  names : List String
  rootMem : root ∈ names
  lookup : ∀ n ∈ names, Covered left right names n

/-- The two selected root procedures have the body alignment checked by this certificate. -/
theorem Certificate.rootBody (cert : Certificate p q root)
    (left : p.findProc? root = some a) (right : q.findProc? root = some b) :
    Body p q cert.names a b := by
  obtain ⟨_,_,before,after,body⟩ := cert.lookup root cert.rootMem
  cases Option.some.inj (before.symm.trans left)
  cases Option.some.inj (after.symm.trans right)
  exact body

def certifyNames (left right : Checked) (names : List String) (root : String) :
    Result (Certificate left right root) := do
  if h : root ∈ names then
    return ⟨names,h,(← checkAll left right names).down⟩
  throw s!"missing linked root '{root}'"

def certify (left right : Checked) (root : String) : Result (Certificate left right root) :=
  certifyNames left right (left.procs.map (·.decl.name)) root

theorem certifyNames_eq (done : certifyNames p q names root = .ok cert) : cert.names = names := by
  unfold certifyNames at done
  split at done
  · obtain ⟨_,_,done⟩ := Result.bind_ok done
    cases done
    rfl
  · contradiction

theorem certify_names (done : certify p q root = .ok cert) :
    cert.names = p.procs.map (·.decl.name) := certifyNames_eq done

section
variable {p q : Checked} {names : List String} {a b : CheckedProc} {i j : Nat}

structure Site (p q : Checked) (names : List String) (a b : CheckedProc) (i j : Nat) : Prop where
  body : Body p q names a b
  local_ : a.decl.nativeLeaf = none
  reached : Point p q a b i j

private def targets (code : Array Instr) (can : Op → Bool) (pc : Nat) : Result (List Nat) :=
  match code[pc]? with
  | some (.step op y n) => .ok (if can op then [y,n] else [y])
  | some (.jump dst) => .ok [dst]
  | _ => .ok []

/-- Raw instructions have both exits. A resolved schedule can use
    a proof of its selected worker's refusal policy. -/
abbrev Live (code : Array Instr) (pc : Nat) (can : Op → Bool := fun _ => true) :=
  Reach [0] (targets code can) pc

theorem Live.entry : Live code 0 can := .root (by simp)

theorem Live.jump (h : Live code i can) (hit : code[i]? = some (.jump j)) : Live code j can :=
  .step h (show targets code can i = .ok [j] by simp [targets,hit]) (by simp)

theorem Live.choose (h : Live code i can) (hit : code[i]? = some (.step op y n))
    (next : j = y ∨ can op ∧ j = n) : Live code j can := by
  have edges : targets code can i = .ok (if can op then [y,n] else [y]) := by simp [targets,hit]
  apply Reach.step h edges
  cases ok : can op <;> simpa [ok] using next

theorem Live.branch (h : Live code i) (hit : code[i]? = some (.step op y n))
    (next : j = y ∨ j = n) : Live code j := h.choose hit (by simpa using next)

/-- Needed only for a command whose worker has no selected instance. -/
def unreachable (code : Array Instr) (pc : Nat) (can : Op → Bool := fun _ => true) : Bool :=
  allFromRoots [0] (targets code can) (· != pc)

theorem unreachable_sound (h : unreachable code i can = true) : ¬ Live code i can := by
  intro visit
  have excluded := allFromRoots_at h visit
  simp at excluded

private theorem left_visit (h : Reach [(0,0)] (edges p q a b) pair) : Live a.code pair.1 := by
  induction h with
  | root mem =>
    cases List.mem_singleton.mp mem
    exact .entry
  | @step current cs child before hit member ih =>
    unfold edges at hit
    dsimp only at hit
    split at hit
    · rename_i k at_
      cases hit
      cases List.mem_singleton.mp member
      exact ih.jump at_
    · rename_i op y n at_
      split at hit <;> try contradiction
      split at hit <;> try contradiction
      cases hit
      apply ih.branch at_
      unfold branches at member
      split at member <;> simp at member
      · cases member; exact .inl rfl
      · rcases member with rfl|rfl <;> simp
    · split at hit <;> cases hit; contradiction
    · contradiction

theorem Site.live (s : Site p q names a b i j) : Live a.code i := left_visit s.reached

theorem Body.enter (pair : Body p q names a b) (local_ : a.decl.nativeLeaf = none) :
    Site p q names a b 0 0 := ⟨pair,local_,.root (by simp)⟩

private theorem Site.valid (s : Site p q names a b i j) :
    ∃ cs, edges p q a b (i,j) = .ok cs ∧ ∀ xy ∈ cs, Site p q names a b xy.1 xy.2 := by
  obtain ⟨cs,h⟩ := s.body.visit s.local_ _ _ s.reached
  exact ⟨cs,h,fun xy member => ⟨s.body,s.local_,.step s.reached h member⟩⟩

theorem Site.jump (s : Site p q names a b i j) (hit : a.code[i]? = some (.jump k)) :
    Site p q names a b k j := by
  obtain ⟨cs,h,here⟩ := s.valid
  simp [edges,hit,pure,Except.pure] at h
  exact here (k,j) (by simp [←h])

theorem Site.exit (s : Site p q names a b i j) (hit : a.code[i]? = some ins)
    (terminal : ins = .fault ∨ ∃ ok, ins = .ret ok) :
    b.code[head b j]? = some ins := by
  obtain ⟨_,h,_⟩ := s.valid
  rcases terminal with rfl|⟨_,rfl⟩ <;> simp only [edges,hit] at h <;> split at h <;>
    first | (rename_i same; exact same.1) | contradiction

theorem Site.faultPriority (s : Site p q names a b i j) (hit : a.code[i]? = some .fault) :
    a.priorityGroupsAt i = b.priorityGroupsAt (head b j) := by
  obtain ⟨_,h,_⟩ := s.valid
  simp only [edges,hit] at h
  split at h <;> try contradiction
  rename_i same
  exact same.2 trivial

theorem Site.step (s : Site p q names a b i j) (hit : a.code[i]? = some (.step op y z)) :
    ∃ l r, b.code[head b j]? = some (.step op l r) ∧ Site p q names a b y l ∧
      (refusal p q op = true → Site p q names a b z r) := by
  obtain ⟨_,h,here⟩ := s.valid
  simp only [edges,hit] at h
  split at h <;> try contradiction
  rename_i op' l r target
  split at h <;> try contradiction
  rename_i same
  obtain ⟨rfl,_⟩ := same
  cases h
  refine ⟨l,r,target,here (y,l) ?_,fun no => here (z,r) ?_⟩
  · unfold branches; split <;> simp
  · unfold branches; split <;> simp_all

theorem Site.priority (s : Site p q names a b i j) (hit : a.code[i]? = some (.step op y z)) :
    a.priorityGroupsAt i = b.priorityGroupsAt (head b j) := by
  obtain ⟨_,h,_⟩ := s.valid
  simp only [edges,hit] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i same
  exact same.2

theorem Body.calls {pc : Nat} (pair : Body p q names a b)
    (fetch : a.code[pc]? = some (.step (.call n ts xs ws) y z)) : n ∈ names :=
  pair.header.2.2.2.2.called fetch

theorem Site.calls (s : Site p q names a b i j)
    (hit : a.code[i]? = some (.step (.call name ts args windows) y z)) : name ∈ names := s.body.calls hit

end
end Vive.Compiler.Correspondence.Alignment
