-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Propagation
import Vive.Core.Check.Capabilities

namespace Vive.Core.Typing

abbrev Frames := Std.HashMap String Flow.Table

/-- Each concrete body has its own stable table. Calls use the named
    signature, so recursive procedures need no unfolding or recursion bound. -/
inductive Contexts (p : Checked) (plan : CallFrame.Plan) : List CheckedProc → Frames → Prop
  | nil : Contexts p plan [] {}
  | external : body q = false → Contexts p plan qs m → Contexts p plan (q::qs) m
  | worker : body q → Flow.Inferred (env p q.decl plan) q.code t →
      Contexts p plan qs m → Contexts p plan (q::qs) (m.insert q.decl.name t)

theorem Contexts.unique (h : Contexts p plan qs a) (k : Contexts p plan qs b) : a = b := by
  induction h generalizing b with
  | nil => cases k; rfl
  | external out _ ih =>
    cases k with
    | worker inside => simp_all
    | external _ t => exact ih t
  | worker inside fixed _ ih =>
    cases k with
    | external out => simp_all
    | worker _ other t =>
      rw [ih t, Analysis.Propagation.Saturates.unique fixed other]

theorem Contexts.procedure (h : Contexts p plan qs m) (distinct : (qs.map (·.decl.name)).Nodup)
    (member : q ∈ qs) (impl : body q) :
    ∃ t, m[q.decl.name]? = some t ∧ Flow.Inferred (env p q.decl plan) q.code t := by
  induction h with
  | nil => simp at member
  | external no _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · simp_all
    exact ih (List.nodup_cons.mp distinct).2 later
  | @worker worker t qs m yes fixed rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨_,by simp,fixed⟩
    obtain ⟨miss,ok⟩ := List.nodup_cons.mp distinct
    have ne : worker.decl.name ≠ q.decl.name := fun eq => miss (by dsimp; rw [eq]; exact List.mem_map_of_mem later)
    simpa [Std.HashMap.getElem?_insert,ne] using ih ok later

def contexts (p : Checked) (plan : CallFrame.Plan) (qs : List CheckedProc) : Decision (Contexts p plan qs) :=
  let get := environments p plan
  let rec go : (qs : List CheckedProc) → Decision (Contexts p plan qs)
    | [] => .found {} .nil
    | q :: qs =>
      match go qs with
      | .failed why no => .failed why (by intro _ h; cases h <;> apply no <;> assumption)
      | .found m more =>
        if impl : body q then
          have same : get.val q.decl = env p q.decl plan := congrFun get.property q.decl
          match same ▸ Flow.infer (get.val q.decl) q.code with
          | .failed why no => .failed why (by intro _ h; cases h <;> simp_all)
          | .found t flow => .found (m.insert q.decl.name t) (.worker impl flow more)
        else .found m (.external (Bool.eq_false_iff.mpr impl) more)
  go qs

/-- All flow information is implicit. A client supplies the call and
    effect contracts. The checker validates these contracts against the
    inferred contexts and the recorded instruction masks. -/
structure Typable (p : Checked) (root : String) (plan : CallFrame.Plan)
    (contracts : Frames → Except Failure Notes) (notes : Notes) : Prop where
  derived : Contexts p plan p.procs notes.frames
  supplied : ∃ data, contracts notes.frames = .ok data ∧ notes = {data with plan,frames := notes.frames,grants := notes.grants}
  typed : WellTyped p root notes

/-- Infer grants for the typed and interleaving readers from one traversal.
    A failed traversal has no feasible table. The final check reports why. -/
def Authority.infer (p : Checked) (q : CheckedProc) (faults : Std.HashSet String) :=
  (Capabilities.states p faults q).toOption.getD {}

def Authority.all (p : Checked) (faults : Std.HashSet String) :=
  if protocols p then p.indexByName (fun q => Authority.infer p q faults) else {}

/-- The inferred annotations and their typing proof, or the first failed obligation. -/
abbrev CheckResult (p : Checked) (root : String) :=
  Certification.Result { notes // WellTyped p root notes }

def usingContexts (p : Checked) (root : String) (plan : CallFrame.Plan)
    (contracts : Frames → Except Failure Notes) (frames : Frames) : CheckResult p root :=
  match contracts frames with
  | .error why => .error why
  | .ok extra =>
    let notes := {extra with plan,frames,grants := Authority.all p extra.faulty}
    match ok : check p root notes with
    | .error why => .error why
    | .ok () => .ok ⟨notes,check_iff.mp ok⟩

def inferWith (p : Checked) (root : String) (plan : CallFrame.Plan)
    (contracts : Frames → Except Failure Notes) : CheckResult p root :=
  match contexts p plan p.procs with
  | .failed why _ => .error why
  | .found frames _ => usingContexts p root plan contracts frames

theorem usingContexts_sound (path : Contexts p plan p.procs frames)
    (ok : usingContexts p root plan contracts frames = .ok cert) :
    Typable p root plan contracts cert.val ∧ cert.val.grants = Authority.all p cert.val.faulty := by
  unfold usingContexts at ok
  split at ok
  · contradiction
  rename_i data got
  dsimp only at ok
  split at ok
  · contradiction
  cases Except.ok.inj ok
  exact ⟨⟨path,⟨data,got,rfl⟩,check_iff.mp (by assumption)⟩,rfl⟩

theorem inferWith_sound (ok : inferWith p root plan contracts = .ok cert) :
    Typable p root plan contracts cert.val ∧ cert.val.grants = Authority.all p cert.val.faulty := by
  unfold inferWith at ok
  split at ok
  · contradiction
  exact usingContexts_sound (by assumption) ok

/-- Preservation, permissions, possible faults and shared inputs come
    from outside. No context or grant assignment is required. -/
def infer (p : Checked) (root : String) (contracts : Notes) :=
  inferWith p root contracts.plan (fun _ => .ok contracts)

end Vive.Core.Typing
