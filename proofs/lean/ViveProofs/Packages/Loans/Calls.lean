-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Loans.Arguments
import ViveProofs.Packages.Loans.Graph

/-! A caller that meets its loan conditions passes suitable arguments to callees and callbacks. -/
namespace ViveProofs.Packages.Loans
open Vive.Core Storage

def arguments (layouts : Std.HashMap String Record) (d : Proc) (ts : List Ty) :=
  ts.toArray.map fun ty => deferredIndex fun _ => StorageInputs.exposed layouts d ty

def passes (d : Proc) (args : List Nat) (invoked : Prop) : Option Nat → Option Nat → Prop
  | none,none => invoked
  | some i,some j => args[j]? = some i ∧ (d.args[i]?).any (·.ty.owns)
  | _,_ => False

def Written (q : CheckedProc) (slot : Option Nat) (target : Key) (types : List Ty) :=
  ∃ args flags yes no, .step (.call target.1 types args flags) yes no ∈ q.code.toList ∧
    passes q.decl args ((target.1,types) ∈ q.callSites.toOption.getD []) slot target.2

def Forwards (q : CheckedProc) (slot : Option Nat) (target : Key) (types : List Ty) :=
  Written q slot target types ∨ slot = none ∧ target.2 = none ∧ q.decl.callback = some (target.1,types)

private theorem called (q : CheckedProc) (invoked : (n,ts) ∈ q.callSites.toOption.getD []) :
    StorageInputs.activeCalls q n ts := by
  unfold StorageInputs.activeCalls CheckedProc.callSites at *
  cases run : q.bodyFlow with
  | error _ => rfl
  | ok flow =>
    have mem : (n,ts) ∈ flow.calls := by simpa [run,Except.map,Except.toOption] using invoked
    cases h : flow.allReachable <;> simp [Except.toOption,Option.all,h,mem]

private theorem folded (items : List α) (f : β → α → β) (test : β → Prop) (hit : α → Prop)
    (ok : ∀ x s, test (f s x) ↔ test s ∨ hit x) (initial : β) :
    test (items.foldl f initial) ↔ test initial ∨ ∃ x ∈ items, hit x := by
  induction items generalizing initial with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,ok]
    simp [or_assoc]

private def link (out : Edges) (dest : Key) (row : Caller) : Edges :=
  out.alter dest fun rows => some (row :: rows.getD [])

private theorem linked (out : Edges) (dest : Key) (row : Caller) :
    x ∈ (link out dest row).getD target [] ↔ x ∈ out.getD target [] ∨ (target = dest ∧ x = row) := by
  rw [link,Std.HashMap.getD_alter]
  by_cases same : dest = target
  · subst dest
    simp [Std.HashMap.getD_eq_getD_getElem?,or_comm]
  · simp [same,Ne.symm same]

private def send (d : Proc) (callee : String) (vars : Arguments) (out : Edges) (j i : Nat) :=
  if (d.args.toArray[i]?).any (·.ty.owns) then link out (callee,some j) ((d.name,some i),vars) else out

private theorem sends (d : Proc) (n : String) (vars : Arguments) (out : Edges) (args : List Nat) :
    row ∈ (Vive.Analysis.Indexed.foldl args out (send d n vars)).getD target [] ↔
    row ∈ out.getD target [] ∨ ∃ i j, args[j]? = some i ∧ (d.args[i]?).any (·.ty.owns) ∧
      target = (n,some j) ∧ row = ((d.name,some i),vars) := by
  let hit := fun (x : Nat × Nat) => (d.args[x.1]?).any (·.ty.owns) ∧ target = (n,some x.2) ∧ row = ((d.name,some x.1),vars)
  have each : ∀ (x : Nat × Nat) out, row ∈ (send d n vars out x.2 x.1).getD target [] ↔ row ∈ out.getD target [] ∨ hit x := by
    intro x acc
    unfold send
    split <;> rename_i h
    · rw [linked]; simp_all [hit]
    · simp_all [hit]
  rw [show row ∈ (Vive.Analysis.Indexed.foldl args out (send d n vars)).getD target [] ↔ _ from
    folded args.zipIdx (fun acc x => send d n vars acc x.2 x.1) (fun e => row ∈ e.getD target []) hit each out]
  simp [hit,List.mk_mem_zipIdx_iff_getElem?]

private def enter (active : Bool) (d : Proc) (n : String) (args : List Nat) (vars : Arguments) (out : Edges) :=
  Vive.Analysis.Indexed.foldl args (if active then link out (n,none) ((d.name,none),vars) else out) (send d n vars)

private theorem enters (active : Bool) (d : Proc) (n : String) (args : List Nat) (vars : Arguments) (out : Edges) :
    row ∈ (enter active d n args vars out).getD target [] ↔
      row ∈ out.getD target [] ∨ target.1 = n ∧ ∃ i, passes d args active i target.2 ∧ row = ((d.name,i),vars) := by
  have start : row ∈ (if active then link out (n,none) ((d.name,none),vars) else out).getD target [] ↔
      row ∈ out.getD target [] ∨ active ∧ target = (n,none) ∧ row = ((d.name,none),vars) := by
    cases active <;> simp [linked]
  rw [enter,sends,start]
  constructor
  · rintro ((old | ⟨live,rfl,rfl⟩) | ⟨i,j,actual,owner,rfl,rfl⟩)
    · exact .inl old
    · exact .inr ⟨rfl,none,live,rfl⟩
    · exact .inr ⟨rfl,some i,⟨actual,owner⟩,rfl⟩
  · rintro (old | ⟨same,i,pass,rfl⟩)
    · exact .inl (.inl old)
    obtain ⟨key,j⟩ := target
    change key = n at same
    subst key
    cases i <;> cases j <;> try contradiction
    · exact .inl (.inr ⟨pass,rfl,rfl⟩)
    · exact .inr ⟨_,_,pass.1,pass.2,rfl,rfl⟩

private def step (live : String → List Ty → Bool) (layouts : Std.HashMap String Record) (stop : String → Bool) (d : Proc) (out : Edges) : Instr → Edges
  | .step (.call n ts args _) .. => if stop n then out else enter (live n ts) d n args (arguments layouts d ts) out
  | _ => out

private def emits (live : String → List Ty → Bool) (layouts : Std.HashMap String Record) (stop : String → Bool)
    (d : Proc) (target : Key) (row : Caller) : Instr → Prop
  | .step (.call n ts args _) .. =>
      !stop n ∧ target.1 = n ∧ ∃ i, passes d args (live n ts) i target.2 ∧ row = ((d.name,i),arguments layouts d ts)
  | _ => False

private theorem emitted (d : Proc) (ins : Instr) (out : Edges) :
    row ∈ (step live layouts stop d out ins).getD target [] ↔
      row ∈ out.getD target [] ∨ emits live layouts stop d target row ins := by
  unfold step emits
  split
  · split <;> rename_i h
    · simp [h]
    · simp [h,enters]
  · simp

private def callback (layouts : Std.HashMap String Record) (stop : String → Bool) (d : Proc) (out : Edges) :=
  d.callback.elim out fun (n,ts) => if stop n then out else enter true d n [] (arguments layouts d ts) out

private def receives (layouts : Std.HashMap String Record) (stop : String → Bool)
    (d : Proc) (target : Key) (row : Caller) :=
  match d.callback with
  | some (n,ts) => !stop n ∧ target = (n,none) ∧ row = ((d.name,none),arguments layouts d ts)
  | none => False

private theorem received (d : Proc) (out : Edges) :
    row ∈ (callback layouts stop d out).getD target [] ↔
      row ∈ out.getD target [] ∨ receives layouts stop d target row := by
  unfold callback receives
  cases cb : d.callback with
  | none => simp
  | some pair =>
    obtain ⟨n,ts⟩ := pair
    cases h : stop n <;> simp [h,enter,Vive.Analysis.Indexed.foldl,linked]

private def body (layouts : Std.HashMap String Record) (stop : String → Bool) (out : Edges) (q : CheckedProc) :=
  q.code.foldl (step (StorageInputs.activeCalls q) layouts stop q.decl) (callback layouts stop q.decl out)

private theorem body_emits (q : CheckedProc) (out : Edges) :
    row ∈ (body layouts stop out q).getD target [] ↔
      row ∈ out.getD target [] ∨ receives layouts stop q.decl target row ∨
        ∃ i ∈ q.code.toList, emits (StorageInputs.activeCalls q) layouts stop q.decl target row i := by
  unfold body
  rw [← Array.foldl_toList, folded q.code.toList (step (StorageInputs.activeCalls q) layouts stop q.decl)
    (fun e => row ∈ e.getD target []) _ (emitted q.decl),received,or_assoc]

theorem caller {p : Checked} (member : q ∈ p.procs) (call : Forwards q i target ts)
    (follow : stop target.1 = false) :
    ((q.decl.name,i),arguments layouts q.decl ts) ∈ (StorageInputs.callers layouts p stop).getD target [] := by
  let row : Caller := ((q.decl.name,i),arguments layouts q.decl ts)
  change row ∈ (p.procs.foldl (body layouts stop) {}).getD target []
  apply (folded p.procs (body layouts stop) (fun e => row ∈ e.getD target []) _ body_emits {}).mpr
  refine .inr ⟨q,member,?_⟩
  rcases call with ⟨args,flags,yes,no,site,pass⟩ | ⟨rfl,role,cb⟩
  · have allowed : passes q.decl args (StorageInputs.activeCalls q target.1 ts) i target.2 := by
      cases i <;> cases j : target.2 <;> simp only [j,passes] at pass ⊢
      all_goals first | exact called q pass | exact pass
    exact .inr ⟨_,site,by simp [emits,follow]; exact ⟨i,allowed,rfl⟩⟩
  · left
    unfold receives
    rw [cb]
    exact ⟨by simp [follow],Prod.ext rfl role,rfl⟩

def Holds (p : Checked) (args : List Ty) (key : Key) :=
  Satisfies p.records args ((StorageInputs.parameterLoans p).getD key [])

private theorem transferred {p : Checked} (member : q ∈ p.procs) (call : Forwards q i target ts)
    (dep : k ∈ (StorageInputs.parameterLoans p).getD target [])
    (use_ : j ∈ expand (arguments (Record.byName p.records) q.decl ts) k) :
    j ∈ (StorageInputs.parameterLoans p).getD (q.decl.name,i) [] := by
  let stop := fun (_ : String) => false
  let layouts := Record.byName p.records
  have row := caller (layouts := layouts) (stop := stop) member call rfl
  let edges := StorageInputs.callers layouts p stop
  let via := (edges.getD target []).flatMap fun (caller,vars) => (expand vars k).map (caller,·)
  have viaHit : ((q.decl.name,i),j) ∈ via := by
    apply List.mem_flatMap.mpr
    exact ⟨_,row,List.mem_map.mpr ⟨_,use_,rfl⟩⟩
  apply (inferred p stop).mpr
  apply Vive.Analysis.Reachable.Reach.step ((inferred p stop).mp dep) rfl
  change ((q.decl.name,i),j) ∈ (if (declared p).contains target then _ :: via else via)
  split
  · exact List.mem_cons_of_mem _ viaHit
  · exact viaHit

private theorem argument {ts : List Ty} {j : Nat} (t : ts[j]? = some ty) :
    expand (arguments layouts d ts) (some j) = StorageInputs.exposed layouts d ty := by
  simp [expand,arguments,t,deferredIndex,Thunk.get]

theorem follows {p : Checked} (member : q ∈ p.procs) (call : Forwards q i target ts)
    (types : ∀ ty ∈ ts, Substitution p.records q.decl args ty)
    (ok : Holds p args (q.decl.name,i)) :
    Holds p (ts.map (·.subst (q.decl.params.zip args))) target := by
  intro k dep
  cases k with
  | none => exact ok none (transferred member call dep (by simp [expand]))
  | some j =>
    intro t supplied
    simp only [List.getElem?_map,Option.map_eq_some'] at supplied
    obtain ⟨actual,atSlot,rfl⟩ := supplied
    apply (types actual (List.mem_of_getElem? atSlot)).exact.mp
    intro k hit
    exact ok k (transferred member call dep (by rwa [argument atSlot]))

theorem requires {p : Checked} (member : q ∈ p.procs) (required : i ∈ q.decl.requiredReadOnly)
    (ok : Holds p args (q.decl.name,none)) : Holds p args (q.decl.name,some i) := by
  have read : (declared p).contains (q.decl.name,some i) := by
    simp only [declared,Std.HashSet.contains_ofList,List.contains_iff_mem,List.mem_flatMap,List.mem_map]
    exact ⟨q,member,i,required,rfl⟩
  intro k dep
  apply ok
  apply (inferred p (fun _ => false)).mpr
  apply Vive.Analysis.Reachable.Reach.step ((inferred p (fun _ => false)).mp dep) rfl
  simp [next,read]

end ViveProofs.Packages.Loans
