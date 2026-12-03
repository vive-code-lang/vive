-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Export.Estimate
import ViveProofs.Cost.Worklist

/-! The frame budget is a sum over syntactic slots, instructions and direct calls. -/
namespace ViveProofs.Cost.Export

open Vive Vive.Source Vive.Surface.Export

open Worklist (weight)

abbrev Rates := String → Estimate
abbrev Table := Std.HashMap String Estimate
abbrev Declarations := Std.HashMap String Declaration

/-- A locals row lists each charged slot, except the empty-list marker. -/
def homes (words : List String) :=
  match (Source.statement words).2 with
  | "locals" :: names => (names.filter (· != "-")).length
  | _ => 0

def direct (words : List String) :=
  match (Source.statement words).2 with
  | "call" :: n :: _ => [n]
  | _ => []

def calls (lines : List Line) := lines.flatMap (direct ·.words)

/-- The cost model counts every formal/local slot and each instruction
    in the original frame. Each explicit direct call adds its callee's
    pair of estimates, with multiplicity. -/
def add (rate : Rates) (initial : Estimate) (lines : List Line) : Estimate :=
  ⟨initial.slots + weight (homes ·.words) lines + weight (fun n => (rate n).slots) (calls lines),
   initial.lines + weight (fun n => (rate n).lines) (calls lines)⟩

def price (d : Declaration) (entry : Bool) (rate : Rates) :=
  add rate ⟨formals d entry,d.body.size⟩ d.body.toList

def frame (ds : Declarations) (root : String) (rate : Rates) (n : String) := price (ds.get! n) (n == root) rate

def read (table : Table) : Rates := fun x => table[x]?.getD {}

theorem line (table : Table) (e : Estimate) (ln : Line) : e.line table ln.words = add (read table) e [ln] := by
  simp only [Estimate.line,add,calls,List.flatMap_cons,List.flatMap_nil,List.append_nil,Worklist.weight_cons,
    Worklist.weight_nil,Nat.add_zero,homes,direct]
  split
  · simp_all
  · rename_i target params eq
    cases h : table[target]? <;> simp [eq,read,h]
  · split <;> simp_all

theorem add_cons (rate) (e) (x) (xs) : add rate (add rate e [x]) xs = add rate e (x :: xs) := by
  simp only [add,Worklist.weight_cons,Worklist.weight_nil,calls,List.flatMap_cons,List.flatMap_nil,List.append_nil,Worklist.weight_append,
    Estimate.mk.injEq]
  omega

theorem fold (table : Table) (ls : List Line) (e : Estimate) :
    ls.foldl (fun cost ln => cost.line table ln.words) e = add (read table) e ls := by
  induction ls generalizing e with
  | nil => simp [add,calls]
  | cons x xs ih => rw [List.foldl_cons,ih,line,add_cons]

theorem estimate_eq (d : Declaration) (entry : Bool) (table) : estimate d entry table = price d entry (read table) := by
  unfold estimate price
  rw [←Array.foldl_toList,fold]

theorem price_congr {f h : Rates} (agree : ∀ n ∈ calls d.body.toList, f n = h n) :
    price d entry f = price d entry h := by
  have eq (p : Estimate → Nat) :
      weight (fun n => p (f n)) (calls d.body.toList) = weight (fun n => p (h n)) (calls d.body.toList) :=
    congrArg List.sum (List.map_congr_left fun n k => congrArg p (agree n k))
  simp only [price,add,eq]

def book (rate : Rates) (n : String) (e : Estimate) : Rates := fun x => if n = x then e else rate x

def charged (ds : Declarations) (root : String) (rate : Rates) (n : String) :=
  book rate n (frame ds root rate n)

theorem read_insert (t : Table) (n : String) (e : Estimate) : read (t.insert n e) = book (read t) n e := by
  funext x
  by_cases h : n = x <;> simp [read,Std.HashMap.getElem?_insert,book,h]

abbrev empty : Rates := fun _ => {}

theorem read_empty : read {} = empty := by funext x; simp [read,empty]

def Fits (e : Estimate) := e.slots ≤ Surface.CallPlan.frameSlots ∧ e.lines ≤ Surface.CallPlan.instructions

theorem fits_eq (e : Estimate) : e.fits ↔ Fits e := by simp [Estimate.fits,Fits]

inductive Account (ds : Declarations) (root : String) : List String → Rates → Prop where
  | start : Account ds root [] empty
  | record : Account ds root names rate → Fits (frame ds root rate n) → Account ds root (names ++ [n]) (charged ds root rate n)

theorem considered : consider ds root t n = some after ↔
    Fits (frame ds root (read t) n) ∧ after = t.insert n (frame ds root (read t) n) := by
  simp only [consider,estimate_eq,frame]
  split <;> simp_all only [Option.some.injEq,fits_eq,true_and,false_and,reduceCtorEq]
  exact eq_comm

private theorem running {order : List String} (base : Account ds root before (read init))
    (ran : order.foldlM (consider ds root) init = some out) : Account ds root (before ++ order) (read out) := by
  induction order generalizing before init with
  | nil => cases Option.some.inj ran; simpa using base
  | cons n ns ih =>
    cases used : consider ds root init n <;> simp only [List.foldlM_cons,used,bind,Option.bind] at ran
    · contradiction
    rename_i next
    obtain ⟨within,eq⟩ := considered.mp used
    have fresh : Account ds root (before ++ [n]) (read next) := by
      rw [eq,read_insert]
      exact .record base within
    simpa using ih fresh ran

theorem inspected {order : List String} (ran : order.foldlM (consider ds root) {} = some out) :
    Account ds root order (read out) := running (before := []) (by rw [read_empty]; exact .start) ran

theorem Account.readable (ok : Account ds root order rate) :
    ∃ table, order.foldlM (consider ds root) {} = some table ∧ read table = rate := by
  induction ok with
  | start => exact ⟨{},rfl,read_empty⟩
  | @record names rate n h fit ih =>
    obtain ⟨table,ran,rfl⟩ := ih
    refine ⟨table.insert n (frame ds root (read table) n),?_,read_insert ..⟩
    have one := considered.mpr ⟨fit,rfl⟩
    simp only [List.foldlM_append,ran,bind,Option.bind,List.foldlM_cons,one,List.foldlM_nil]; rfl

theorem estimates_iff {ds : Declarations} : (estimates ds root order).isSome ↔ ∃ rate, Account ds root order.toList rate := by
  rw [estimates,←Array.foldlM_toList,Option.isSome_iff_exists]
  exact ⟨fun ⟨_,ok⟩ => ⟨_,inspected ok⟩,fun ⟨_,ok⟩ => let ⟨t,run,_⟩ := ok.readable; ⟨t,run⟩⟩

theorem Account.fits (ok : Account ds root order rate) (here : n ∈ order) : Fits (rate n) := by
  induction ok with
  | start => contradiction
  | @record names rate v h fit ih =>
    by_cases same : v = n
    · subst v; simpa [charged,book] using fit
    simp only [List.mem_append,List.mem_singleton] at here
    simpa [charged,book,same] using ih (here.resolve_right (Ne.symm same))

theorem Account.absent (ok : Account ds root order rate) (gone : n ∉ order) : rate n = {} := by
  induction ok with
  | start => rfl
  | record _ _ ih =>
    simp only [List.mem_append,List.mem_singleton,not_or] at gone
    simpa [charged,book,Ne.symm gone.2] using ih gone.1

/-- The first frame whose estimate exceeds either bound. Each cost
    recorded in the preceding sequence has passed both bounds. -/
def Overflow (ds : Declarations) (root : String) (order : List String) :=
  ∃ before n rest rate, order = before ++ n :: rest ∧
    Account ds root before rate ∧ ¬ Fits (frame ds root rate n)

private theorem skipped : consider ds root t n = none ↔ ¬ Fits (frame ds root (read t) n) := by
  simp only [consider,estimate_eq,frame]
  split <;> simp_all [fits_eq]

private theorem first {order : List String} (base : Account ds root before (read init))
    (ran : order.foldlM (consider ds root) init = none) : Overflow ds root (before ++ order) := by
  induction order generalizing before init with
  | nil => contradiction
  | cons n ns ih =>
    cases h : consider ds root init n
    · exact ⟨before,n,ns,read init,rfl,base,skipped.mp h⟩
    rename_i next
    obtain ⟨fit,eq⟩ := considered.mp h
    have taken : Account ds root (before ++ [n]) (read next) := by
      rw [eq,read_insert]
      exact .record base fit
    simp only [List.foldlM_cons,h,bind,Option.bind] at ran
    simpa using ih taken ran

theorem overflow_iff {ds : Declarations} : estimates ds root order = none ↔ Overflow ds root order.toList := by
  rw [estimates,←Array.foldlM_toList]
  constructor
  · intro h
    exact first (before := []) (by rw [read_empty]; exact .start) h
  rintro ⟨before,n,rest,rate,eq,done_,big⟩
  obtain ⟨t,ok,rfl⟩ := done_.readable
  rw [eq,List.foldlM_append,ok]
  simp only [bind,Option.bind,List.foldlM_cons,skipped.mpr big]

end ViveProofs.Cost.Export
