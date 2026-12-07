-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Elaboration.Place
import Vive.Core.Check.Declared.Representation
import Vive.Core.Check.Declared.HomeProducts

/-! An opened product supplies a type and physical home for each
    generated field. The parent precedes the child in the slot array. -/
namespace Vive.Core.Check.Homes
open Typing Result

def field (rs : List Record) (origin : LayoutSite) :=
  (env {records := rs,procs := []} {(default : Proc) with origin := origin.file, issuedIn := origin.issuedIn} {}).projectField

def read (rs : List Record) (origin : LayoutSite) (slots : Frame) (parent : Nat × Nat) :=
  slots[parent.1]?.bind fun c => field rs origin c.1 parent.2

def Valid (rs : List Record) (origin : LayoutSite) (slots : Frame) :=
  ∀ (i : Nat) c, slots[i]? = some c → ∀ parent, c.2 = some parent →
    parent.1 < i ∧ read rs origin slots parent = some c.1

private theorem step (g : Env) (i j : Nat) :
    read g.records g.caller.layoutSite (frame g.slots) (i,j) = g.project i ⟨false,[j]⟩ := by
  simp only [read,frame,List.getElem?_map,Array.getElem?_toList,Env.project]
  cases g.slots[i]? with
  | none => rfl
  | some s =>
    change g.projectField s.ty j = _
    simp [bind,Option.bind]
    cases g.projectField s.ty j <;> rfl

theorem valid_iff (g : Env) : Valid g.records g.caller.layoutSite (frame g.slots) ↔ Signature.Homes g := by
  constructor
  · rintro valid ⟨s,i⟩ mem ⟨p,j⟩ loan
    have got := List.mem_zipIdx_iff_getElem?.mp mem
    have pos := valid i (cell s) (by simp [frame,got]) (p,j) (by simpa using loan)
    rw [step] at pos
    exact ⟨pos.1,beq_iff_eq.mpr pos.2⟩
  intro homes i c got parent h
  simp only [frame,List.getElem?_map] at got
  obtain ⟨s,mem,rfl⟩ := Option.map_eq_some.mp got
  obtain ⟨p,j⟩ := parent
  have pos := homes (s,i) (List.mem_zipIdx_iff_getElem?.mpr mem) (p,j) (by simpa using h)
  rw [step]
  exact ⟨pos.1,eq_of_beq pos.2⟩

theorem valid_plain {xs : Frame} (all : ∀ c ∈ xs, c.2 = none) : Valid rs origin xs := by
  intro i c mem _ some_
  rw [all c (List.mem_of_getElem? mem)] at some_
  contradiction

structure Appends (rs : List Record) (origin : LayoutSite) (xs ys : Frame)
    (before after : PlaceOperands.Plan := {}) : Prop where
  pref : xs <+: ys
  keeps : Valid rs origin xs → Valid rs origin ys
  groups : ∀ {g}, Agrees rs origin ys g → Groups g before → Groups g after

theorem Appends.refl (xs : Frame) : Appends rs origin xs xs plan plan := ⟨by simp,id,fun _ => id⟩

theorem Appends.trans (a : Appends rs origin xs ys before mid) (b : Appends rs origin ys zs mid after) :
    Appends rs origin xs zs before after :=
  ⟨a.pref.trans b.pref,fun v => b.keeps (a.keeps v),fun h p => b.groups h (a.groups (h.prefix b.pref) p)⟩

theorem Appends.frames (a : Appends rs origin xs ys before after) : Appends rs origin xs ys :=
  ⟨a.pref,a.keeps,fun _ => id⟩

theorem Appends.add (xs ys : Frame)
    (links : ∀ c ∈ ys, ∀ parent, c.2 = some parent →
      parent.1 < xs.length ∧ read rs origin xs parent = some c.1) : Appends rs origin xs (xs ++ ys) plan plan := by
  refine ⟨List.prefix_append ..,?_,fun _ => id⟩
  intro ok i c hit parent link
  by_cases old : i < xs.length
  · obtain ⟨prior,read_⟩ := ok i c (by rwa [List.getElem?_append_left old] at hit) parent link
    exact ⟨prior,by simpa [read,List.getElem?_append_left (Nat.lt_trans prior old)] using read_⟩
  rw [List.getElem?_append_right (by omega)] at hit
  obtain ⟨prior,read_⟩ := links c (List.mem_of_getElem? hit) parent link
  exact ⟨by omega,by simpa [read,List.getElem?_append_left prior] using read_⟩

theorem Appends.plain (xs ys : Frame) (none_ : ∀ c ∈ ys, c.2 = none) : Appends rs origin xs (xs ++ ys) plan plan := by
  apply add
  intro c mem p hit
  rw [none_ c mem] at hit
  contradiction

theorem Appends.push (xs : Array Slot) (s : Slot) (none_ : s.placeHome = none) :
    Appends rs origin (frame xs) (frame (xs.push s)) plan plan := by
  rw [show frame (xs.push s) = frame xs ++ [cell s] by simp [frame]]
  exact plain _ _ (by simp [none_])

private theorem project {slots : Array Slot} {idx j : Nat} {r : Record} (slot : slots[idx]?.map (·.ty) = some (.named n ts))
    (found : records.find? (·.name == n) = some r)
    (opened : (r.canOpenAt origin && r.cases.isEmpty) = true)
    (f : (r.fieldsAt ts)[j]? = some member) :
    read records origin (frame slots) (idx,j) = some member.ty := by
  obtain ⟨s,ok,ty⟩ := Option.map_eq_some.mp slot
  have lookup : findDecl? records Record.name n = some r := by rwa [findDecl?_eq]
  obtain ⟨allowed,empty⟩ := Bool.and_eq_true_iff.mp opened
  have none_ : r.cases = [] := by simpa using empty
  simp [guard,none_,read,frame,ok,field,env,Env.projectField,Env.record,ty,lookup,f,empty,Proc.layoutSite,Record.canReadFieldAt,Record.canReadFieldFrom,Record.canOpenAt,allowed]

private theorem Appends.opened {children : List Slot} {n : String} {args : List Ty} {r : Record}
    (parent : slots[root]?.map (·.ty) = some (.named n args))
    (found : records.find? (·.name == n) = some r)
    (opened : (r.canOpenAt origin && r.cases.isEmpty) = true)
    (types : children.map (·.ty) = (r.fieldsAt args).map Field.ty)
    {fresh : ∀ i ∈ List.range' slots.size (r.fieldsAt args).length, root < i}
    (base : Appends records origin (frame slots) (frame (slots ++ children.toArray))) :
    Appends records origin (frame slots) (frame (slots ++ children.toArray)) plan
      (plan.append ⟨root,List.range' slots.size (r.fieldsAt args).length⟩ fresh) := by
  refine ⟨base.pref,base.keeps,fun compatible valid p mem => ?_⟩
  obtain prior | now := List.mem_append.mp mem
  · exact valid _ prior
  cases List.mem_singleton.mp now
  simp only [frame,Array.toList_append,List.map_append,List.toList_toArray] at compatible
  have item : (frame slots)[root]?.map Cell.ty = some (.named n args) := by
    simpa [frame,List.getElem?_map,Function.comp_def] using parent
  rw [←findDecl?_eq] at found
  have result := compatible.fresh item found opened (by simpa [Function.comp_def] using types)
  have size : children.length = (r.fieldsAt args).length := by simpa using congrArg List.length types
  simpa [size] using result

theorem expose {b out : PlaceOperands.Builder} (ok : b.expose rs d root = .ok (out,indices)) :
    Appends rs d.layoutSite (frame b.slots) (frame out.slots) b.plan out.plan := by
  simp only [PlaceOperands.Builder.expose,pure_bind] at ok
  split at ok
  · cases ok; exact .refl _
  split at ok <;> try contradiction
  rename_i n ts named
  split at ok <;> try contradiction
  rename_i r found
  split at ok <;> try contradiction
  rename_i opened
  have bound : root < b.slots.size := by
    by_cases no : root < b.slots.size
    · exact no
    rw [getElem!_neg b.slots root no] at named
    contradiction
  have parent : b.slots[root]?.map (·.ty) = some (.named n ts) := by
    rw [getElem?_pos b.slots root bound,←getElem!_pos b.slots root bound]
    exact congrArg some named
  cases Except.ok.inj ok
  apply Appends.opened (fresh := PlaceOperands.fieldAfter named) parent found opened
  · apply List.ext_getElem (by simp)
    intro j hj hj'
    simp
  simp only [frame,Array.toList_append,List.map_append,List.toList_toArray]
  apply Appends.add
  intro c mem pos h
  obtain ⟨slot,here,rfl⟩ := List.mem_map.mp mem
  obtain ⟨⟨f,j⟩,field_,rfl⟩ := List.mem_map.mp here
  cases Option.some.inj h
  exact ⟨by simpa using bound,project parent found opened (List.mem_zipIdx_iff_getElem?.mp field_)⟩

theorem place {b out : PlaceOperands.Builder} (ok : b.place rs d root fields = .ok (out,i)) :
    Appends rs d.layoutSite (frame b.slots) (frame out.slots) b.plan out.plan := by
  induction fields generalizing b root with
  | nil => cases Except.ok.inj ok; exact .refl _
  | cons n fs ih =>
    rw [PlaceOperands.Builder.place,List.foldlM_cons] at ok
    obtain ⟨⟨next,k⟩,done,rest⟩ := bind_ok ok
    obtain ⟨⟨_,_⟩,_,done⟩ := bind_ok done
    obtain ⟨⟨worker,idx⟩,added,done⟩ := bind_ok done
    cases Except.ok.inj done
    exact (expose added).trans (ih rest)

private theorem fieldActual (ok : PlaceOperands.fieldActual rs d line b n formal byValue = .ok (out,k)) :
    Appends rs d.layoutSite (frame b.slots) (frame out.slots) b.plan out.plan := by
  simp only [PlaceOperands.fieldActual,pure_bind] at ok
  repeat' first
    | cases Except.ok.inj ok; exact .refl _
    | cases Except.ok.inj ok; exact Appends.push _ _ rfl
    | obtain ⟨⟨_,_⟩,added,done⟩ := bind_ok ok; cases Except.ok.inj done; exact place added
    | split at ok
    | obtain ⟨_,_,ok⟩ := bind_ok ok
    | contradiction

theorem actual (ok : PlaceOperands.actual rs d line b n formal byValue = .ok (out,k)) :
    Appends rs d.layoutSite (frame b.slots) (frame out.slots) b.plan out.plan := by
  simp only [PlaceOperands.actual,pure_bind] at ok
  repeat' first
    | exact fieldActual ok
    | cases Except.ok.inj ok; exact Appends.push _ _ rfl
    | split at ok

private theorem bindNames {cmd : String} {args : List (String × Nat)} {state : PlaceOperands.Builder × List String}
    (ok : args.foldlM (init := state) (fun (b,ns) (n,i) => do
      let (next,name) ← PlaceOperands.actual rs d line b n none ((cmd == "set" || cmd == "dup") && i == 1)
      return (next,name :: ns)) = .ok out) :
    Appends rs d.layoutSite (frame state.1.slots) (frame out.1.slots) state.1.plan out.1.plan := by
  induction args generalizing state with
  | nil => cases Except.ok.inj ok; exact .refl _
  | cons n fs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨⟨next,_⟩,done,rest⟩ := bind_ok ok
    obtain ⟨⟨worker,idx⟩,added,done⟩ := bind_ok done
    cases Except.ok.inj done
    exact (actual added).trans (ih rest)

set_option maxHeartbeats 800000 in
private theorem resolvePlaces (ok : PlaceOperands.resolvePlaces rs d line b = .ok (out,k)) :
    Appends rs d.layoutSite (frame b.slots) (frame out.slots) b.plan out.plan := by
  unfold PlaceOperands.resolvePlaces at ok
  repeat' first
    | (cases Except.ok.inj ok
       first
       | exact .refl _
       | exact place work
       | exact bindNames work)
    | obtain ⟨_,work,ok⟩ := Result.bind_ok ok
    | simp only [pure_bind] at ok
    | split at ok
    | contradiction

theorem operation (ok : PlaceOperands.operation rs d line b = .ok (out,k)) :
    Appends rs d.layoutSite (frame b.slots) (frame out.slots) b.plan out.plan := by
  obtain ⟨_,_,placed,opened⟩ := PlaceOperands.operation_cases ok
  have prior := resolvePlaces placed
  cases opened
  · exact prior
  · exact prior.trans (.push _ _ rfl)

open Elaboration

private theorem fresh_literal (sz : (ByteLiterals.bind pool data loc).2.size ≠ pool.size) :
    (ByteLiterals.bind pool data loc).2.back!.placeHome = none := by
  unfold ByteLiterals.bind at *
  split <;> rename_i h
  · rw [h] at sz; contradiction
  · simp only [Array.back!_push]

theorem literal {b out : Builder} (ok : b.literal d line token = .ok (out,name)) :
    Appends rs d.layoutSite (frame b.slots) (frame out.slots) b.plan out.plan := by
  simp only [Builder.literal,pure_bind] at ok
  split at ok
  · obtain ⟨v,_,ok⟩ := bind_ok ok
    generalize eq : ByteLiterals.bind b.byteLiterals v line.location = pair at ok
    obtain ⟨k,pool⟩ := pair
    split at ok
    · cases Except.ok.inj ok; exact .refl _
    rename_i added
    have here := fresh_literal (pool := b.byteLiterals) (data := v) (loc := line.location) (by simpa [eq] using added)
    rw [eq] at here
    cases Except.ok.inj ok
    exact .push _ _ here
  obtain ⟨v,_,ok⟩ := bind_ok ok
  cases v with
  | none => cases ok; exact .refl _
  | some n =>
    dsimp only at ok
    split at ok
    · cases ok; exact .refl _
    · cases ok; exact .push _ _ rfl

end Vive.Core.Check.Homes
