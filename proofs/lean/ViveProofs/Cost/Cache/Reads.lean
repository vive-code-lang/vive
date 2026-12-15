-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Walk
import Vive.Core.Check.Names
import ViveProofs.Cost.Cache.Formals

/-! Inputs read by the body worklist. The transfer scope can observe
    records and the slots, input modes, windows and exits of direct callees.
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

def raw (d : Proc) : Proc :=
  {(default : Proc) with
    name := d.name, args := d.args, locals := d.locals,
    valueInputs := d.valueInputs, requiredReadOnly := d.requiredReadOnly,
    yes := d.yes,no := d.no,childWindows := d.childWindows}

def frame (d : Proc) := if named d then raw (Admission.header d) else raw d

theorem raw_key (h : raw x = raw y) : frame x = frame y := by
  have idempotent (d) : frame (raw d) = frame d := rfl
  rw [←idempotent x,←idempotent y,h]

theorem header_key (h : Admission.header x = Admission.header y) (left : named x) (right : named y) :
    frame x = frame y := by simp [frame,left,right,h]

def LookupEq (p q : Program) (call : Option String) :=
  ∀ n, call = some n → (findProc p n).map frame = (findProc q n).map frame

structure Similar (s t : TransferScope) : Prop where
  records : s.program.records = t.program.records
  decl : s.decl = t.decl
  slot : s.slot = t.slot
  binding : s.bindingSites = t.bindingSites

private theorem before {x : Result α} {f g : α → Result β} (same : ∀ x, f x = g x) :
    (x >>= f) = (x >>= g) := by rw [funext same]

private theorem finish {a b : Result α} {f : α → Result β} (eq : a = b) : (a >>= f) = (b >>= f) := by rw [eq]

private theorem lookup {x y : Result Proc} {f g : Proc → Result α} (eq : x.map frame = y.map frame)
    (same : ∀ a, f a = g a) (full : ∀ a, g a = g (raw a)) (clean : ∀ a, named a → g (Admission.header a) = g a) :
    (x >>= f) = (y >>= g) := by
  have trim (d) : g d = g (frame d) := by
    unfold frame
    split
    · exact (clean d (by assumption)).symm.trans (full _)
    · exact full d
  cases x <;> cases y
  · cases Except.error.inj eq; rfl
  · contradiction
  · contradiction
  · rename_i x y
    change f x = g y
    rw [same x,trim x,trim y,Except.ok.inj eq]

private theorem reads_eq :
    ScalarInputs.readsLent p (Admission.header d) ty (formal v) = ScalarInputs.readsLent p d ty v := by
  simp only [ScalarInputs.readsLent,args_eq,List.findIdx_eq_getD_findIdx?,List.findIdx?_map,List.length_map]
  rfl

theorem transfer_eq (h : Similar a b) (calls : LookupEq a.program b.program (name op)) :
    Check.transfer a pc held s op = Check.transfer b pc held s op := by
  rcases a with ⟨⟨rs,procs,methods⟩,d,slots,notes⟩
  rcases b with ⟨⟨_,ds,ms⟩,_,_,_⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  cases op
  case destination v | object v | protocol v => cases v <;> rfl
  case caseOf src label fields borrowed => cases borrowed <;> rfl
  case fillRange _ first _ _ => cases first <;> rfl
  case call n ts args windows =>
    simp only [Check.transfer]
    apply before
    intro _
    apply lookup (calls n rfl)
    · intro; rfl
    · intro; rfl
    · intro v valid
      simp only [args_eq,List.zip_map_right,List.forIn_map]
      apply finish
      apply each
      intro ⟨i,arg⟩ mem z
      have called := (List.of_mem_zip mem).2
      have ori (v : Slot) : (formal v).origins = v.origins := rfl
      have head_ : (v.args.map formal).head?.any (·.name == (formal arg).name) = v.args.head?.any (·.name == arg.name) := leading
      cases h : arg.origins
      · simp only [Prod.map,id_eq,ori,h,mutable_eq,live_eq,reads_eq,head_,windows_eq] <;> rfl
      · simp only [Prod.map,id_eq,ori,h,mutable_eq,live_eq,loan_eq valid called h] <;> rfl
  all_goals rfl

structure Compatible (p q : Program) (code : Array Instr) : Prop where
  records : p.records = q.records
  source : (p.procs.map Proc.name).Nodup
  replacement : (q.procs.map Proc.name).Nodup
  call : ∀ ins ∈ code, LookupEq p q (target ins)

theorem indexed {p : Program} (unique : (p.procs.map Proc.name).Nodup) (n : String) :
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

private theorem normalized (v : Proc) : (frame v).args.map formal = v.args.map formal := by
  unfold frame
  split <;> try rfl
  simp only [raw,args_eq,List.map_map]
  rfl

private theorem frame_yes (v : Proc) : (frame v).yes = v.yes := by unfold frame; split <;> rfl
private theorem frame_no (v : Proc) : (frame v).no = v.no := by unfold frame; split <;> rfl

private theorem zipped {xs ys : List Slot} {args : List Nat} (eq : xs.map formal = ys.map formal)
    {f : Slot × Nat → α → Id (ForInStep α)} (stable : ∀ x z, f (Prod.map formal id x) z = f x z) :
    forIn (xs.zip args) init f = forIn (ys.zip args) init f := by
  have f_eq : (fun x z => f (Prod.map formal id x) z) = f := funext fun x => funext (stable x)
  have same (xs : List Slot) : forIn ((xs.map formal).zip args) init f = forIn (xs.zip args) init f := by
    rw [List.zip_map_left,List.forIn_map,f_eq]
  rw [←same xs,←same ys,eq]

theorem uses (h : Compatible p q code) (mem : ins ∈ code) :
    Check.LoanLiveness.uses (index p) d slots ins = Check.LoanLiveness.uses (index q) d slots ins := by
  have call := h.call _ mem
  cases ins <;> try rfl
  case step op y n =>
    cases op <;> try rfl
    case call key ts args windows =>
      have same := callee h.source h.replacement (call key rfl)
      let x := (index p).get! key
      let z := (index q).get! key
      have args_ : x.args.map formal = z.args.map formal := by rw [←normalized x,←normalized z,same]
      have lookup (slots : List Slot) (name : String) :
          (((slots.map formal).zip args).find? (·.1.name == name)).map Prod.snd =
            ((slots.zip args).find? (·.1.name == name)).map Prod.snd := by
        rw [List.zip_map_left,List.find?_map,Option.map_map]
        rfl
      have found (name : String) :
          ((x.args.zip args).find? (·.1.name == name)).map Prod.snd =
            ((z.args.zip args).find? (·.1.name == name)).map Prod.snd := by
        rw [←lookup x.args,←lookup z.args,args_]
      unfold x z at found args_
      have yes_ := congrArg Proc.yes same
      have no_ := congrArg Proc.no same
      simp only [frame_yes,frame_no] at yes_ no_
      simp only [Check.LoanLiveness.uses,Proc.withExitMasks,Proc.withExitMask,Vive.Analysis.withMembers,
        Proc.boundLenders_get,yes_,no_,found,Id.run,bind_pure]
      apply zipped args_
      intro ⟨arg,i⟩ z
      rfl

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
  dsimp only [move,setup]
  rw [binding_sites (d := d) ok]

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
  simp only [emit,code,ok.records]
  cases e : c.code[pc]! <;> try rfl
  case step op y n =>
    rw [e] at here
    change LookupEq c.scope.program q (name op) at here
    simp only [accepted_eq,outcomes_eq ok here]
    rfl

private theorem visit_eq {c : Config} (ok : Compatible c.scope.program q c.code) :
    visit c report_ = visit (move c q) report_ := by
  funext ⟨pc,input⟩ rest ⟨seen,rows⟩
  simp only [visit,Vive.Analysis.Worklist.Ordered.visit,expand,emit_eq ok]
  rfl

theorem walk_eq (ok : Compatible p q code) :
    walkStates p d code quiet plan observe flag = walkStates q d code quiet plan observe flag := by
  let c := setup p d code d.slots.toArray quiet plan flag
  have compatible : Compatible c.scope.program q c.code := ok
  have emitted : visit c observe = visit (move c q) observe := visit_eq compatible
  unfold c at emitted
  simp only [walkStates_run,configure ok,emitted]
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
  simp only [Check.flow,walkStates_run,config]

end ViveProofs.Cost.Cache.Reads
