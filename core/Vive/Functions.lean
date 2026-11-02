import Vive.Elaborate
import Vive.SystemOps

/-! A function value carries a code index and environment data. The index
    ranges over a program's procedure table. Lowering an indirect call uses a
    pure tag comparison and the ordinary call or tail instruction at each arm.
    Unrecognized indices take the caller's explicit failure path. -/
namespace Vive.Functions

open Language

inductive Mode (Cut : Type) where
  | call (cut : Cut) (yes no : Nat)
  | tail

def Mode.enter (mode : Mode Cut) (target : Nat) : Instr Op Cut :=
  match mode with
  | .call k yes no => .call k target yes no
  | .tail => .tail target

/-- The table is dense from `first`. Entries are ordinary procedure numbers,
    so multiple function values can refer to the same code with different environments. -/
def lookup (first tag : Nat) (targets : List Nat) : Option Nat :=
  if first ≤ tag then targets[tag - first]? else none

def lower (compareTag : Nat → Op) (mode : Mode Cut) (failure : Nat) :
    Nat → Nat → List Nat → List (Instr Op Cut)
  | _, _, [] => [.jump failure]
  | first, pc, proc :: rest =>
    .prim (compareTag first) (pc+1) (pc+2) :: mode.enter proc ::
      lower compareTag mode failure (first+1) (pc+2) rest

def compatible [DecidableEq T] (p : Program T Op Cut) (entry : T) (exits : T × T)
    (targets : List Nat) : Bool :=
  targets.all fun id => p[id]?.any fun f => decide (f.entry = entry ∧ f.exits = exits)

theorem selected_signature [DecidableEq T] {p : Program T Op Cut} {targetId : Nat}
    (sig : compatible p entry exits targets = true) (hit : lookup first tag targets = some targetId) :
    ∃ f, p[targetId]? = some f ∧ f.entry = entry ∧ f.exits = exits := by
  unfold lookup at hit
  split at hit
  · have checked := List.all_eq_true.mp sig targetId (List.mem_of_getElem? hit)
    cases found : p[targetId]? with
    | none => simp [found] at checked
    | some f => exact ⟨f, rfl, by simpa [found] using checked⟩
  · contradiction

/-- A syntactic condition on an enclosing erased image. -/
def Embedded (p : Image Op Cut) (f pc : Nat) (code : List (Instr Op Cut)) : Prop :=
  ∀ j instr, code[j]? = some instr → fetch p f (pc+j) = some instr

theorem embedded_append {p : Image Op Cut} {before code after : List (Instr Op Cut)}
    (atProc : p[f]? = some (before ++ code ++ after)) : Embedded p f before.length code := by
  intro j i hi
  have hj : j < code.length := (List.getElem?_eq_some_iff.mp hi).1
  simp [fetch, atProc, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    show before.length + j - before.length = j by omega, List.getElem?_append_left hj, hi]

private theorem Embedded.tail2 {code : List (Instr Op Cut)} (here : Embedded p f pc (a :: b :: code)) :
    Embedded p f (pc+2) code := by
  intro j i atJ
  have h := here (j+2) i (show (_ :: _ :: code)[(j+1)+1]? = some i by simpa using atJ)
  simpa only [show pc + (j+2) = pc+2+j by omega] using h

def steps (first tag : Nat) : List Nat → Nat
  | [] => 1
  | _ :: tail => if tag = first then 2 else 1 + steps (first+1) tag tail

private theorem lookup_cons (first tag proc : Nat) (rest : List Nat) :
    lookup first tag (proc :: rest) =
      if tag = first then some proc else lookup (first+1) tag rest := by
  by_cases same : tag = first
  · subst tag; simp [lookup]
  · by_cases prior : tag < first
    · simp [same, lookup, Nat.not_le.mpr prior, show ¬first + 1 ≤ tag by omega]
    · have h : first+1 ≤ tag := by omega
      have sub : tag-first = (tag-(first+1))+1 := by omega
      simp [lookup, same, Nat.le_of_not_lt prior, h, sub]

/-- Execute the emitted dispatch instructions in the raw machine. The result
    is precisely a lookup in the procedure table followed by ONE normal call,
    including the actual argument/frame partition. The proof covers a checker
    with an out-of-range code index, which branches to the supplied failure label. -/
theorem dispatch_refines (rt : Runtime X Op Cut E G) (image : Image Op Cut)
    (compareTag : Nat → Op) (mode : Mode Cut) (failure first pc f tag : Nat)
    (targets : List Nat) (x : X) (g : G) (turn : Turn E)
    (readsTag : ∀ k, first ≤ k → k < first + targets.length → rt.prim (compareTag k) x g turn.env =
      some (.next (decide (tag = k)) x g))
    (here : Embedded image f pc (lower compareTag mode failure first pc targets)) :
    run rt image (.active f pc x) g (List.replicate (steps first tag targets) turn) =
      dispatch rt turn f pc x g (match lookup first tag targets with
        | some id => mode.enter id
        | none => .jump failure) := by
  induction targets generalizing first pc with
  | nil =>
    have h := here 0 (.jump failure) (by simp [lower])
    simp only [Nat.add_zero] at h
    simp [steps, lookup, step, run, h, dispatch]
  | cons proc rest ih =>
    have headRead := readsTag first (Nat.le_refl _) (by simp)
    have firstI := here 0 (.prim (compareTag first) (pc+1) (pc+2)) (by simp [lower])
    have secondI := here 1 (mode.enter proc) (by simp [lower])
    simp only [Nat.add_zero] at firstI
    rw [lookup_cons]
    by_cases same : tag = first
    · have fired : step rt image turn (.active f pc x) g = some (.active f (pc+1) x,g) := by
        simp [step, firstI, dispatch, headRead, same, pick]
      simp only [if_pos same, steps, Nat.reduceAdd, Option.some.injEq, List.replicate_succ,
        List.replicate_zero, run, fired, Option.bind_some, pure, bind, Option.bind]
      cases mode with
      | tail => simp [step, secondI, dispatch, Mode.enter]
      | call k yes no => cases h : rt.split k x <;> simp [step, secondI, dispatch, Mode.enter, h]
    · have miss : step rt image turn (.active f pc x) g = some (.active f (pc+2) x,g) := by
        simp [step, firstI, dispatch, headRead, same, pick]
      simp only [if_neg same, steps, Nat.one_add, List.replicate_succ, run, miss,
        Option.bind_some, Option.bind, bind, pure]
      have tailHere : Embedded image f (pc+2) (lower compareTag mode failure (first+1) (pc+2) rest) :=
        (show Embedded image f pc (_ :: _ :: _) from here).tail2
      have tailRead : ∀ k, first+1 ≤ k → k < first+1+rest.length →
          rt.prim (compareTag k) x g turn.env = some (.next (decide (tag = k)) x g) := by
        intro k lo hi
        exact readsTag k (by omega) (by simp; omega)
      rw [ih (first+1) (pc+2) tailRead tailHere]
      cases lookup (first+1) tag rest <;> cases mode <;> rfl

def wordTest (reg tag : Nat) : System.Op := .test .eq (.reg reg) (.lit tag.toUInt64)

/-- The actual System primitive reads its tag from the environment register.
    A word-sized discriminator can only identify entries in the stated range. -/
theorem wordTest_reads (x : System.State) (reg : Nat) (w : UInt64) (found : System.getWord? x reg = some w)
    (k : Nat) (fits : k < 2^64) (env : Bool) :
    System.runtime.prim (wordTest reg k) x () env =
      some (.next (decide (w.toNat = k)) x ()) := by
  have equal : w = k.toUInt64 ↔ w.toNat = k := by
    rw [eq_comm, UInt64.ofNat_eq_iff_mod_eq_toNat]
    simp [Nat.mod_eq_of_lt fits, eq_comm]
  have cmp : (w == UInt64.ofNat k) = decide (w.toNat = k) :=
    Bool.eq_iff_iff.mpr (by simpa only [beq_iff_eq, decide_eq_true_eq] using equal)
  simp [System.runtime, wordTest, System.exec, Vive.Core.IR.Arg.eval, found, Vive.Core.IR.Cmp.eval, cmp]

/-- A complete word-dispatch refinement for any enclosing System program.
    Its only dynamic premise is the contents of the actual register. -/
theorem system_dispatch (image : Image System.Op System.Cut) (mode : Mode System.Cut)
    (reg failure first pc f : Nat) (targets : List Nat) (x : System.State) (w : UInt64)
    (turn : Turn Bool) (found : System.getWord? x reg = some w)
    (range : first + targets.length ≤ 2^64)
    (here : Embedded image f pc (lower (wordTest reg) mode failure first pc targets)) :
    run System.runtime image (.active f pc x) () (List.replicate (steps first w.toNat targets) turn) =
      dispatch System.runtime turn f pc x () (match lookup first w.toNat targets with
        | some id => mode.enter id
        | none => .jump failure) :=
  dispatch_refines _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun k _ hi => wordTest_reads x reg w found k (Nat.lt_of_lt_of_le hi range) turn.env) here

end Vive.Functions
