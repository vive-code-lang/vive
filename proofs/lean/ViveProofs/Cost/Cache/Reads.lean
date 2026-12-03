-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow
import Vive.Core.Check.Names

/-! Inputs read by the body worklist. The transfer scope can observe
    records and the formal slots, windows and exits of direct callees.
    Changes to unrelated procedure implementations are invisible. -/
namespace ViveProofs.Cost.Cache.Reads

open Vive.Core
open Check (TransferScope findProc)
open Check.Flow

def name : Op → Option String
  | .call n .. => some n
  | _ => none

def target : Instr → Option String
  | .step op .. => name op
  | _ => none

def frame (d : Proc) : Proc :=
  {(default : Proc) with
    name := d.name, args := d.args, locals := d.locals,
    yes := d.yes,no := d.no,childWindows := d.childWindows}

def LookupEq (p q : Program) (call : Option String) :=
  ∀ n, call = some n → (findProc p n).map frame = (findProc q n).map frame

structure Similar (s t : TransferScope) : Prop where
  records : s.program.records = t.program.records
  decl : s.decl = t.decl
  slot : s.slot = t.slot
  binding : s.bindingSites = t.bindingSites

private theorem before {x : Result α} {f g : α → Result β} (same : ∀ x, f x = g x) :
    (x >>= f) = (x >>= g) := by rw [funext same]

private theorem lookup {x y : Result Proc} {f g : Proc → Result α} (eq : x.map frame = y.map frame)
    (same : ∀ a, f a = g a) (trim : ∀ a, g a = g (frame a)) : (x >>= f) = (y >>= g) := by
  cases x <;> cases y
  · cases Except.error.inj eq; rfl
  · contradiction
  · contradiction
  · rename_i x y
    change f x = g y
    rw [same x,trim x,trim y,Except.ok.inj eq]

theorem transfer_eq (h : Similar a b) (calls : LookupEq a.program b.program (name op)) :
    Check.transfer a pc held s op = Check.transfer b pc held s op := by
  rcases a with ⟨⟨rs,procs,methods⟩,d,slots,notes⟩
  rcases b with ⟨⟨_,ds,ms⟩,_,_,_⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  cases op <;> try rfl
  case destination v | object v | protocol v => cases v <;> try rfl
  case caseOf src label fields borrowed => cases borrowed <;> rfl
  case call n ts args windows =>
    simp only [Check.transfer]
    apply before
    intro _
    apply lookup (calls n rfl)
    · intro; rfl
    · intro; rfl

structure Compatible (p q : Program) (code : Array Instr) : Prop where
  records : p.records = q.records
  source : (p.procs.map Proc.name).Nodup
  replacement : (q.procs.map Proc.name).Nodup
  call : ∀ ins ∈ code, LookupEq p q (target ins)

private theorem indexed {p : Program} (unique : (p.procs.map Proc.name).Nodup) (n : String) :
    (Std.HashMap.ofList (p.procs.map fun d => (d.name,d))).get! n =
      (findDecl? p.procs Proc.name n).getD default := by
  rw [Std.HashMap.get!_eq_getElem!,Std.HashMap.getElem!_eq_get!_getElem?,indexed_findDecl? unique]
  cases findDecl? p.procs Proc.name n <;> rfl

def index (p : Program) := Std.HashMap.ofList (p.procs.map fun d => (d.name,d))

private theorem callee {p q : Program} (a : (p.procs.map Proc.name).Nodup) (b : (q.procs.map Proc.name).Nodup)
    (hit : (findProc p n).map frame = (findProc q n).map frame) :
    frame ((index p).get! n) = frame ((index q).get! n) := by
  unfold index
  rw [indexed a,indexed b]
  unfold findProc at hit
  cases x : findDecl? p.procs Proc.name n <;> cases y : findDecl? q.procs Proc.name n <;> simp_all [Except.map]

theorem uses (h : Compatible p q code) (mem : ins ∈ code) :
    Check.LoanLiveness.uses (index p) d slots ins = Check.LoanLiveness.uses (index q) d slots ins := by
  have call := h.call _ mem
  cases ins <;> try rfl
  case step op y n =>
    cases op <;> try rfl
    case call key ts args windows =>
      have same := callee h.source h.replacement (call key rfl)
      have args_ := congrArg Proc.args same
      have yes_ := congrArg Proc.yes same
      have no_ := congrArg Proc.no same
      simp only [frame] at args_ yes_ no_
      simp only [Check.LoanLiveness.uses,Proc.liveOnExit,args_,yes_,no_]

theorem effects (h : Compatible p q code) :
    Check.LoanLiveness.bindingEffects p d code i = Check.LoanLiveness.bindingEffects q d code i := by
  unfold Check.LoanLiveness.bindingEffects
  apply Array.map_congr_left
  intro ins m
  have same := uses (d := d) (slots := d.slots.toArray) h m
  unfold index at same
  rw [same]

theorem binding_sites (h : Compatible p q code) :
    Check.LoanLiveness.bindingSites p d code = Check.LoanLiveness.bindingSites q d code := by
  funext pc holder
  unfold Check.LoanLiveness.bindingSites
  rw [effects h]

theorem Compatible.here (h : Compatible p q code) (pc : Nat) : LookupEq p q (target code[pc]!) := by
  by_cases bound : pc < code.size
  · rw [getElem!_pos code pc bound]; exact h.call _ (Array.getElem_mem bound)
  rw [getElem!_neg code pc bound]
  change LookupEq p q none
  simp [LookupEq]

private def move (c : Config) (p : Program) :=
  {c with scope := {c.scope with program := p}}

private theorem configure (ok : Compatible p q code) :
    setup q d code slots quiet plan flag = move (setup p d code slots quiet plan flag) q := by
  simp only [move,setup,binding_sites ok]

private theorem outcomes_eq {c : Config} (ok : Compatible c.scope.program q c.code)
    (call : LookupEq c.scope.program q (name op)) :
    outcomes c pc s loans op = outcomes (move c q) pc s loans op := by
  have same : Similar c.scope (move c q).scope := ⟨ok.records,rfl,rfl,rfl⟩
  have changed (held) := transfer_eq (pc := pc) (held := held) (s := s) same call
  simp only [outcomes,changed]
  rfl

private theorem emit_eq {c : Config} (ok : Compatible c.scope.program q c.code) :
    emit c pc x tail = emit (move c q) pc x tail := by
  have here := ok.here pc
  have code : (move c q).code = c.code := rfl
  simp only [emit,code]
  cases e : c.code[pc]! <;> try rfl
  case step op y n =>
    rw [e] at here
    change LookupEq c.scope.program q (name op) at here
    simp only [outcomes_eq ok here]
    rfl

private theorem visit_eq {c : Config} (ok : Compatible c.scope.program q c.code) :
    visit c report_ = visit (move c q) report_ := by
  funext ⟨pc,input⟩ rest ⟨seen,rows⟩
  simp only [visit,emit_eq ok]
  rfl

theorem walk_eq (ok : Compatible p q code) :
    walkStates p d code quiet plan observe flag = walkStates q d code quiet plan observe flag := by
  let c := setup p d code d.slots.toArray quiet plan flag
  have compatible : Compatible c.scope.program q c.code := ok
  have emitted : visit c observe = visit (move c q) observe := visit_eq compatible
  unfold c at emitted
  simp only [walkStates,configure ok,emitted]
  rfl

/-- The entire result, including diagnostic strings, agrees. The
    local code, current frame, refusal facts, and sparse call plan
    are inputs; other bodies can use different instructions. -/
theorem flow_eq (ok : Compatible p q code) :
    Check.flow p d code quiet plan = Check.flow q d code quiet plan := by
  simp only [Check.flow,walk_eq ok]

theorem refusal_eq {left right : Std.HashSet String} (same : left.contains = right.contains) :
    Check.flow p d code left plan = Check.flow p d code right plan := by
  have config (d code slots flag) : setup p d code slots left plan flag = setup p d code slots right plan flag := by
    unfold setup
    rw [same]
  simp only [Check.flow,walkStates,config]

end ViveProofs.Cost.Cache.Reads
