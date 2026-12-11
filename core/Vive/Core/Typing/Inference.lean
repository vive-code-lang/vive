-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Principal
import Vive.Core.Typing.Authority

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

def usingContexts (p : Checked) (root : String) (plan : CallFrame.Plan)
    (contracts : Frames → Except Failure Notes) (frames : Decision (Contexts p plan p.procs)) :
    Decision (Typable p root plan contracts) :=
  match frames with
  | .failed why no => .failed why fun _ h => no _ h.derived
  | .found frames path =>
    match data : contracts frames with
    | .error why => .failed why (by
      intro n h
      obtain ⟨_,ok,_⟩ := h.supplied
      rw [h.derived.unique path, data] at ok
      contradiction)
    | .ok extra =>
      let notes := {extra with plan,frames,grants := Authority.all p extra.faulty}
      match checked : check p root notes with
      | .ok () => .found notes ⟨path,⟨extra,data,rfl⟩,check_iff.mp checked⟩
      | .error why => .failed why (by
        intro n h
        obtain ⟨_,ok,eq⟩ := h.supplied
        have same := h.derived.unique path
        rw [same, data] at ok
        cases Except.ok.inj ok
        rw [same] at eq
        have valid := check_iff.mpr (Authority.replace h.typed)
        rw [eq] at valid
        change check p root notes = .ok () at valid
        rw [checked] at valid
        contradiction)

def inferWith (p : Checked) (root : String) (plan : CallFrame.Plan)
    (contracts : Frames → Except Failure Notes) :=
  usingContexts p root plan contracts (contexts p plan p.procs)

/-- Deciding existence does not need a candidate frame table. -/
instance (p : Checked) (root : String) (plan : CallFrame.Plan) (contracts : Frames → Except Failure Notes)
    : Decidable (∃ notes, Typable p root plan contracts notes) :=
  match inferWith p root plan contracts with
  | .found n h => isTrue ⟨n,h⟩
  | .failed _ no => isFalse fun ⟨n,h⟩ => no n h

def checked (d : Decision (Typable p root plan contracts)) :
    Except Failure { notes // WellTyped p root notes } :=
  match d with
  | .found n h => .ok ⟨n,h.typed⟩
  | .failed why _ => .error why

theorem checked_sound (d : Decision (Typable p root plan contracts)) (ok : checked d = .ok cert) :
    Typable p root plan contracts cert.val := by
  cases d with
  | found _ h => cases Except.ok.inj ok; exact h
  | failed => contradiction

theorem checked_iff (d : Decision (Typable p root plan contracts)) :
    (checked d).isOk ↔ ∃ notes, Typable p root plan contracts notes := by
  cases d with
  | found n h => exact ⟨fun _ => ⟨n,h⟩,fun _ => rfl⟩
  | failed _ no => exact ⟨by intro h; contradiction,fun ⟨n,h⟩ => (no n h).elim⟩

theorem checked_grants (ok : checked (inferWith p root plan contracts) = .ok cert) :
    cert.val.grants = Authority.all p cert.val.faulty := by
  unfold inferWith usingContexts at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  dsimp only at ok
  split at ok
  · cases Except.ok.inj ok; rfl
  · contradiction

/-- Preservation, permissions, possible faults and shared inputs come
    from outside. No context or grant assignment is required. -/
def infer (p : Checked) (root : String) (contracts : Notes) :=
  checked (inferWith p root contracts.plan (fun _ => .ok contracts))

theorem infer_iff : (infer p root contracts).isOk ↔
    ∃ frames grants, Contexts p contracts.plan p.procs frames ∧ WellTyped p root {contracts with frames,grants} := by
  unfold infer
  rw [checked_iff]
  constructor
  · rintro ⟨n,path,⟨_,same,eq⟩,typed⟩
    cases Except.ok.inj same
    exact ⟨n.frames,n.grants,path,eq ▸ typed⟩
  · rintro ⟨m,grants,path,typed⟩
    exact ⟨_,path,⟨contracts,rfl,rfl⟩,typed⟩

end Vive.Core.Typing
