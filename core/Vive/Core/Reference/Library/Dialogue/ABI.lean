-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Log
import Vive.Core.Reference.Provider.Memory

/-! Determine a dialogue's reply profiles from the logical C
    argument frames. Retained inputs come from the caller. The
    provider owes a written value only in a published output slot. -/
namespace Vive.Core.Reference.Library.Dialogue

open Machine (findProc)
open Provider (Written Supplies)

def Output.declared (d : Proc) (b : Bool) (s : Slot) (i : Nat) : Output :=
  if d.liveOnExit b s then
    if s.live then .keep i else if s.ty = .word then .word else .value
  else .vacant

def layout (d : Proc) (ok : Bool) : Layout :=
  Array.ofFn fun i : Fin d.args.length => Output.declared d ok d.args[i] i

def abi (d : Proc) : Replies := ⟨layout d true,layout d false⟩

def payload (t : Ty) (v : Value) := t = .word → ∃ w, v = .word w

/-- The caller-side ABI commit plus the staged writes which are
    observable on that particular reply. -/
def Published (d : Proc) (args : Slots) (ok : Bool) (slots : Slots) :=
  ∃ staged, Written payload d ok staged ∧ slots = Provider.commit d args staged ok

theorem published (h : Provider.Contract shape d args m out)
    (word : ∀ v, shape .word v → ∃ w, v = .word w) :
    Published d args out.ok out.slots := by
  obtain ⟨staged,writes,eq⟩ := h.frame
  refine ⟨staged,fun s i used => ?_,eq⟩
  obtain ⟨v,atSlot,shaped⟩ := writes s i used
  refine ⟨v,atSlot,fun ty => ?_⟩
  rw [ty] at shaped
  exact word v shaped

theorem Published.layout (h : Published d args ok slots) : ((abi d).on ok).holds args slots := by
  have chosen : (abi d).on ok = Dialogue.layout d ok := by cases ok <;> rfl
  rw [chosen]
  obtain ⟨staged,writes,rfl⟩ := h
  intro i valid
  have inside : i < d.args.length := by simpa [Dialogue.layout] using valid
  let s := d.args[i]
  have here : d.args[i]? = some s := getElem?_pos d.args i inside
  simp only [Dialogue.layout,Array.getElem_ofFn]
  change (Output.declared d ok s i).matches args (Provider.commit d args staged ok)[i]!
  unfold Output.declared
  split
  · rename_i live
    cases before : s.live
    · obtain ⟨v,read,shape⟩ := writes.output (inputs := args) here before live
      simp only [Bool.false_eq_true,↓reduceIte]
      split
      · rename_i ty
        obtain ⟨w,rfl⟩ := shape ty
        exact ⟨w,read⟩
      · exact ⟨v,read⟩
    · simp [Output.matches,Provider.commit_at here,live,before]
  · rename_i gone
    simp [Output.matches,Provider.commit_at here,gone]

private def profile (q : CheckedProc) : Option (Target × Replies) :=
  match q.decl.nativeLeaf with
  | some (.external symbol) => some (.external symbol,abi q.decl)
  | _ => none

def Declared (p : Checked) (name : Target) (r : Replies) :=
  ∃ q ∈ p.procs, (p.findProc? q.decl.name).bind profile = some (name,r)

/-- Check the target before resolving a name and constructing its ABI.
    The first declaration of a shadowed name is itself a candidate. -/
instance : Decidable (Declared p name r) := by
  refine decidable_of_iff (∃ q ∈ p.procs, name.providedBy q ∧
    (p.findProc? q.decl.name).bind profile = some (name,r)) ⟨?_,?_⟩
  · rintro ⟨q,mem,_,hit⟩
    exact ⟨q,mem,hit⟩
  · rintro ⟨q,_,hit⟩
    obtain ⟨d,found,info⟩ := Option.bind_eq_some.mp hit
    rw [Checked.findProc?_eq] at found
    have same : d.decl.name = q.decl.name := by simpa using List.find?_some found
    refine ⟨d,List.mem_of_find?_eq_some found,?_,by rwa [same]⟩
    unfold profile at info
    split at info <;> cases info
    rename_i sym native
    simp [Target.providedBy,native]

theorem Declared.found (h : Declared p port r) :
    ∃ symbol name callee, port = .external symbol ∧ findProc p name = .ok callee ∧
      callee.decl.nativeLeaf = some (.external symbol) ∧ abi callee.decl = r := by
  obtain ⟨q,_,hit⟩ := h
  obtain ⟨d,resolved,info⟩ := Option.bind_eq_some.mp hit
  unfold profile at info
  split at info <;> cases info
  rename_i sym native
  exact ⟨sym,q.decl.name,d,rfl,by simp only [findProc,resolved],native,rfl⟩

def Issued (p : Checked) : Script → Prop
  | .done .. => True
  | .branch _ yes no => Issued p yes ∧ Issued p no
  | .call name _ r yes no => Declared p name r ∧ Issued p yes ∧ Issued p no

instance issuedDecidable (p) (s) : Decidable (Issued p s) := by
  cases s with
  | done => exact isTrue trivial
  | branch _ yes no | call _ _ _ yes no =>
    haveI := issuedDecidable p yes
    haveI := issuedDecidable p no
    unfold Issued; infer_instance

theorem Issued.native {script : Script} (h : Issued p script) : script.native := by
  induction script with
  | done => trivial
  | branch _ _ _ iy ino => exact ⟨iy h.1,ino h.2⟩
  | call _ _ _ _ _ iy ino =>
    obtain ⟨_,_,_,rfl,_⟩ := h.1.found
    exact ⟨trivial,iy h.2.1,ino h.2.2⟩

theorem Issued.supplied (h : Issued p script) (given : Supplies p oracle Published) :
    Supplied p oracle script e host := by
  induction script generalizing e host with
  | done => trivial
  | branch _ _ _ iy ino =>
    unfold Supplied; split
    · exact iy h.1
    · exact ino h.2
  | call name _ r _ _ iy ino =>
    obtain ⟨sym,_,d,rfl,target,ext,rfl⟩ := h.1.found
    rintro _ _ _ ⟨out,answer,rfl,rfl⟩
    have promised := given _ d _ target ext _ _ _ _ _ answer
    refine ⟨out.ok,out.slots,rfl,promised.layout,?_⟩
    split
    · exact iy h.2.1
    · exact ino h.2.2

/-- The proof reader verifies the supplied operations and their ABI
    profiles against the actual checked declarations. -/
theorem Implements.external {script : Script} (cert : Implements p q inputs script)
    (issued : Issued p script) (given : Supplies p oracle Published) :
    Returned p (Provider.recording oracle emitted) q inputs e (host,[]) result mem (last,xs) ↔
      Trace p oracle script e host xs result mem last :=
  cert.logged_iff issued.native (issued.supplied given)

theorem Implements.replayed {script : Script} {driver : Provider.Driver σ} {e : Env}
    (cert : Implements p q inputs script) (issued : Issued p script)
    (given : Supplies p driver.oracle Published)
    (ran : ((driver.recording emitted).run p e.policy fuel (Machine.frame q (e.slots inputs)) [] e.mem (host,[])).toOption.map
      Subtype.val = some (stop,mem,last,events)) :
    Trace p driver.oracle script e host events (visible q.decl.args.length stop) mem last := by
  apply (cert.external issued given).mp
  refine ⟨stop,?_,rfl⟩
  obtain ⟨outcome,_,value⟩ := Option.map_eq_some'.mp ran
  have step := outcome.property
  simp only [value,Provider.Driver.recording_oracle] at step
  exact step

/-- Verify the expected dialogue and all its declared native profiles. -/
def CheckedScript (p : Checked) (q : CheckedProc) (s : Cells) (expect : Script) :=
  dialogue? expect.ports p q s = some expect ∧ Issued p expect
instance : Decidable (CheckedScript p q s script) := by unfold CheckedScript; infer_instance

theorem CheckedScript.behavior (ok : CheckedScript p q s script) : Implements p q s script := dialogue_sound ok.1

theorem CheckedScript.recorded (ok : CheckedScript p q s script) (provided : Supplies p oracle Published) :
    Returned p (Provider.recording oracle emitted) q s e (host,[]) result mem (last,xs) ↔
      Trace p oracle script e host xs result mem last :=
  Implements.external ok.behavior ok.2 provided

end Vive.Core.Reference.Library.Dialogue
