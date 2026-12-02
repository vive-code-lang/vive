-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Prefix
import Vive.Analysis.Reachable

/-! A necessary provider result along a checked control path. We remove
    only the success edges that have been proved to require that result. -/
namespace Vive.Core.Reference.Provider.Requires

open Analysis.Reachable

def excludes (test : NativeLeaf → Bool) : Supply :=
  fun d _ ok _ => d.nativeLeaf.any test = true → ok = false

private def rejected (cut : List String) : Op → Bool
  | .call name .. => cut.contains name
  | _ => false

def successors (cut : List String) (proc : CheckedProc) (pc : Nat) : Result (List Nat) :=
  match proc.code[pc]? with
  | some (.jump j) => .ok [j]
  | some (.step op yes no) => .ok (if rejected cut op then [no] else [yes,no])
  | _ => .ok []

/-- Starting from entry, overapproximate both results of every primitive.
    Only calls in the cut may be known to refuse. -/
abbrev Reaches (cut : List String) (proc : CheckedProc) := Reach [0] (successors cut proc)

private theorem follow (atPC : Reaches cut proc pc)
    (site : proc.code[pc]? = some (.step op yes no))
    (ok : Bool) (fail : rejected cut op = true → ok = false) :
    Reaches cut proc (if ok then yes else no) := by
  have edges : successors cut proc pc = .ok (if rejected cut op then [no] else [yes,no]) := by
    simp [successors,site]
  refine .step atPC edges ?_
  cases block : rejected cut op
  · cases ok <;> simp
  · simp [fail block]

def Denied (p : Checked) (test : NativeLeaf → Bool) (cut : List String) : Prop :=
  ∀ name ∈ cut, ∀ q, p.findProc? name = some q →
    (∀ leaf, q.decl.nativeLeaf = some leaf → test leaf = true) ∧
    (∀ pc, Reaches cut q pc → q.code[pc]? ≠ some (.ret true))

/-- A cut may cross recursive calls. Induction follows the finite actual
    histories, so a cycle alone cannot justify a successful return. -/
theorem reachable (closed : Denied p test cut)
    (path : Provider.History p policy (excludes test) q start pc slots) : Reaches cut q pc := by
  induction path with
  | entry => exact .root (by simp)
  | @jump q start pc slots dst _ ins ih =>
    exact .step (children := [dst]) ih (by simp [successors,ins]) (by simp)
  | op _ site raw ih =>
    apply follow ih site
    intro bad
    unfold rejected at bad
    split at bad <;> contradiction
  | denied _ site _ ih | windowRefused _ site _ ih => exact follow ih site false (by simp)
  | scheduled _ site raw ih => apply follow ih site; cases raw <;> intro denied <;> contradiction
  | call _ site _ found _ ret ih body =>
    apply follow ih site
    intro bad
    rw [← Checked.findProc?_eq] at found
    have miss := (closed _ (List.contains_iff_mem.mp bad) _ found).2 _ body
    apply Bool.eq_false_iff.mpr
    intro yes
    rw [yes] at ret
    exact miss ret
  | native _ site _ found leaf given ih =>
    apply follow ih site
    intro bad
    rw [← Checked.findProc?_eq] at found
    have selected := (closed _ (List.contains_iff_mem.mp bad) _ found).1 _ leaf
    exact given (by simp [leaf,selected])

/-- Prove that no reached instruction satisfies a predicate. -/
def avoids? (cut : List String) (q : CheckedProc) (forbidden : Instr → Bool) :
    Option (PLift (∀ pc, Reaches cut q pc → ∀ ins, q.code[pc]? = some ins → forbidden ins = false)) :=
  match walked : reachableFromRoots [0] (successors cut q) with
  | .error _ => none
  | .ok pcs =>
    if safe : pcs.all (fun pc => !(q.code[pc]?.any forbidden)) then
      some ⟨by
        intro pc reached ins site
        have visited := ((reachableFromRoots_exact walked).2.1 pc).mpr reached
        have ok := List.all_eq_true.mp safe pc visited
        simpa [site] using ok⟩
    else none

private def noSuccess (test : NativeLeaf → Bool) (cut : List String) (q : CheckedProc) :=
  (q.decl.nativeLeaf.isNone || q.decl.nativeLeaf.any test) &&
    (avoids? cut q (· matches .ret true)).isSome

def check (p : Checked) (test : NativeLeaf → Bool) (cut : List String) :=
  cut.all fun name => (p.findProc? name).any (noSuccess test cut)

theorem checked (accepted : check p test cut = true) : Denied p test cut := by
  intro name member q found
  have ok := List.all_eq_true.mp accepted name member
  simp only [found,Option.any,noSuccess,Bool.and_eq_true] at ok
  constructor
  · intro leaf binding
    simpa [binding] using ok.1
  · intro pc reached ret
    obtain ⟨cert,_⟩ := Option.isSome_iff_exists.mp ok.2
    have impossible := cert.down pc reached _ ret
    contradiction

/-- Ghost observation. The extra bit records whether an actual matching
    provider has returned success. It cannot change branch selection. -/
def marked (test : NativeLeaf → Bool) (oracle : Oracle σ) : Oracle (σ × Bool) :=
  fun leaf args mem state out final =>
    oracle leaf args mem state.1 out final.1 ∧ final.2 = (state.2 || (test leaf && out.ok))

theorem observe_step (step : Step p policy oracle f stack m state next final) (prior : Bool) :
    ∃ bit, Step p policy (marked test oracle) f stack m (state,prior) next (final,bit) := by
  cases step with
  | ordinary ran => exact ⟨prior,.ordinary ran⟩
  | foreign call =>
    cases call with
    | dispatch site prepared found native observed =>
      exact ⟨_,.foreign (.dispatch site prepared found native ⟨observed,rfl⟩)⟩

theorem observe_run (done : Execution p policy oracle f stack m state result after final) (prior : Bool) :
    ∃ bit, Execution p policy (marked test oracle) f stack m (state,prior) result after (final,bit) := by
  induction done generalizing prior with
  | stop last =>
    obtain ⟨bit,h⟩ := observe_step (test := test) last prior
    exact ⟨bit,.stop h⟩
  | next first _ ih =>
    obtain ⟨mid,run⟩ := observe_step (test := test) first prior
    obtain ⟨bit,rest⟩ := ih mid
    exact ⟨bit,.next run rest⟩

/-- The same prefix invariant handles an instruction still inside a
    nested call and a root that has already returned. -/
theorem unchanged (step : Step p policy (marked test oracle) f stack m state next final)
    (initial : state.2 = false → Current p policy (excludes test) root args f stack)
    (unseen : final.2 = false) :
    validNext p policy (excludes test) root args next := by
  cases step with
  | ordinary ran =>
    have plain := Step.ordinary (oracle := (closed : Oracle Unit)) (host := ()) ran
    exact plain.valid (by intro _ _ _ _ _ _ _ _ _ _ bad; contradiction) (initial unseen)
  | foreign call =>
    cases call with
    | dispatch site prepared found native observation =>
      obtain ⟨_,eq⟩ := observation
      rw [eq,Bool.or_eq_false_iff] at unseen
      obtain ⟨_,saved,prior⟩ := initial unseen.1
      refine ⟨_,saved,History.native prior site prepared (resolved found) native ?_⟩
      intro tested
      simp only [native,Option.any] at tested
      simpa [tested] using unseen.2

private theorem no_observation (done : Execution p policy (marked test oracle) f stack m state result after final)
    (initial : state.2 = false → Current p policy (excludes test) root args f stack)
    (unseen : final.2 = false) :
    validNext p policy (excludes test) root args (.stop result after) := by
  induction done with
  | stop last => exact unchanged last initial unseen
  | next first _ ih => exact ih (unchanged first initial) unseen

/-- Any successful return of a covered procedure requires a successful
    response from the designated provider within this invocation. -/
theorem required (accepted : check p test cut = true) (member : name ∈ cut)
    (found : p.findProc? name = some q)
    (done : Execution p policy (marked test oracle) (Machine.frame q args) [] m (host,false)
      (.returned true slots) after (final,seen)) : seen = true := by
  cases seen
  · obtain ⟨_,path,ret⟩ := no_observation done (fun _ => ⟨_,.root,.entry⟩) rfl
    exact ((checked accepted name member q found).2 _ (reachable (checked accepted) path) ret).elim
  · rfl

theorem observe_prefix (path : Prefix p policy oracle root args m host f stack mem state) :
    ∃ bit, Prefix p policy (marked test oracle) root args m (host,false) f stack mem (state,bit) := by
  induction path with
  | begin => exact ⟨false,.begin⟩
  | next _ step ih =>
    obtain ⟨prior,earlier⟩ := ih
    obtain ⟨bit,now⟩ := observe_step (test := test) step prior
    exact ⟨bit,.next earlier now⟩

private theorem unseen_at
    (path : Prefix p policy (marked test oracle) root args m host f stack mem state)
    (unseen : state.2 = false) : Current p policy (excludes test) root (entrySlots root args) f stack := by
  induction path with
  | begin => exact ⟨_,.root,.entry⟩
  | next _ step ih => exact unchanged step ih unseen

/-- A selected instruction cannot run before the required successful
    response. Unlike the return theorem, this also covers a prefix that
    may later fault, refuse or loop forever. -/
theorem before (accepted : check p test cut = true) (required : (avoids? cut q target).isSome = true)
    (path : Prefix p policy (marked test oracle) root args m (host,false) f stack mem (state,bit))
    (proc : f.proc = q) (site : q.code[f.pc]? = some ins) (hit : target ins = true) : bit = true := by
  cases bit
  · obtain ⟨_,_,path⟩ := unseen_at path rfl
    have reached := reachable (checked accepted) path
    rw [proc] at reached
    obtain ⟨evidence,_⟩ := Option.isSome_iff_exists.mp required
    rw [evidence.down _ reached _ site] at hit
    contradiction
  · rfl

end Vive.Core.Reference.Provider.Requires
