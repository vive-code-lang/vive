-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.StaticWord
import ViveProofs.Parser.Layout.Rendering
import ViveProofs.Parser.Total.Result
import ViveProofs.CoreSyntax.Types.Expression

/-! A code mask combines assigned bit positions. The family and member
    names are lexical. Only a selected condition is a word expression. -/
namespace ViveProofs.Parser.Layout.Static.Mask
open Vive.Surface Frame
open CoreSyntax.Types (Each)
open Logical.CodeScope (atPath)
open Total (Result)
open Frame.StaticWord (applyMask memberMask)

private theorem located (r : Except String α) :
    atPath path (r.mapError (site,·)) = .ok x ↔ r = .ok x := by
  cases r <;> simp [atPath,Except.mapError,failAt]

private theorem locatedResult (r : Except String α) :
    Result path (atPath path (r.mapError (site,·))) := by
  cases r <;> first | trivial | exact Result.syntaxError _ _

theorem condition (op : Token) (mask : op.text = "maskof")
    (hit : CodeMask.member? item = some (key,some e)) :
    Frame.StaticWord.callOperand op item = e := by
  unfold CodeMask.member? at hit
  cases read : namedArgument? item with
  | none => cases bare : item.bareName? <;> simp [read,bare] at hit
  | some pair =>
    obtain ⟨label,value⟩ := pair
    simp only [read,Option.some.injEq,Prod.mk.injEq] at hit
    simp [Frame.StaticWord.callOperand,mask,read,hit.2]

def Assigned (row : String × Nat) (mask : Nat) := row.2 < 64 ∧ mask = 1 <<< row.2

def Selected (group : CodeGroup) (item : Expr) (condition : Int → Prop) (mask : Nat) :=
  ∃ key test n, CodeMask.member? item = some (key,test) ∧ group.byName[key.text]? = some n ∧ n < 64 ∧
    if test.isSome then ∃ w, condition w ∧ (if w = 0 then 0 else 1 <<< n) = mask
    else 1 <<< n = mask

private def price (path : String) (group : CodeGroup) (book : Token) (item? : Option Token) :=
  atPath path ((CodeMask.value group book item?).mapError ((item?.getD book).toSite,·))

private theorem member_iff :
    price path group book (some key) = .ok bit ↔
      ∃ n, group.byName[key.text]? = some n ∧ n < 64 ∧ 1 <<< n = bit := by
  unfold price
  rw [located]
  cases h : group.byName[key.text]? with
  | none => simp [CodeMask.value,CodeGroup.value,h,throw,bind,Except.bind]
  | some n =>
    by_cases fit : n < 64 <;> simp [CodeMask.value,CodeGroup.value,h,CodeGroup.bit,fit,bind,Except.bind]

private theorem selected_iff {read : Unit → Except String Int} {condition : Int → Prop}
    (val : ∀ w, read () = .ok w ↔ condition w) :
    memberMask path op (price path group book) item read = .ok mask ↔
      Selected group item condition mask := by
  unfold memberMask Selected
  cases CodeMask.member? item with
  | none => simp [failAt]
  | some pair =>
    obtain ⟨key,test⟩ := pair
    simp only [Option.some.injEq,Prod.mk.injEq,and_assoc,exists_eq_left']
    rw [bind_result]
    simp only [member_iff]
    cases price_ : group.byName[key.text]? with
    | none => simp [price_]
    | some n =>
      simp only [price_,Option.some.injEq,exists_eq_left']
      cases test with
      | none => simp [pure,Except.pure,bind,Except.bind,price_]
      | some t =>
        simp only [←val]
        cases read () <;> simp [bind,Except.bind,pure,Except.pure]
        split <;> simp_all [and_assoc]

def join (parts : List Nat) := parts.foldl (· ||| ·) 0

private theorem fold_iff {R : α → Nat → Prop} {read : α → Except String Nat}
    (h : ∀ i n, read i = .ok n ↔ R i n) (items : List α) (start : Nat) :
    (items.foldlM (fun bits i => do return bits ||| (← read i)) start) = .ok n ↔
      ∃ parts, Each R items parts ∧ parts.foldl (· ||| ·) start = n := by
  induction items generalizing start with
  | nil =>
    constructor
    · intro eq; exact ⟨[],.nil,Except.ok.inj eq⟩
    · rintro ⟨_,none,eq⟩; cases none; exact congrArg Except.ok eq
  | cons i rest ih =>
    simp only [List.foldlM_cons,bind_assoc,pure_bind,bind_result,h,ih]
    constructor
    · rintro ⟨key,hit,parts,each,eq⟩
      exact ⟨key :: parts,.cons hit each,eq⟩
    · rintro ⟨_,each,eq⟩
      cases each with
      | cons hit tail => exact ⟨_,hit,_,tail,eq⟩

theorem whole_iff : CodeMask.value group book none = .ok n ↔
    ∃ parts, Each Assigned group.members.toList parts ∧ join parts = n := by
  let read := fun (row : String × Nat) => CodeGroup.bit book.text row.1 row.2
  change group.members.foldlM (fun a p => do return a ||| (← read p)) 0 = .ok n ↔ _
  rw [←Array.foldlM_toList]
  apply fold_iff (read := read)
  rintro ⟨key,x⟩ m
  by_cases fit : x < 64 <;> simp [read,CodeGroup.bit,Assigned,fit,eq_comm]

def Parts (group : CodeGroup) (args : Array Expr)
    (child : Fin args.size → Int → Prop) (parts : List Nat) :=
  if args.size = 1 then Each Assigned group.members.toList parts
  else Each (fun i => Selected group args[i.val] (child i)) (List.finRange args.size).tail parts

def Value (books : StaticWord.Scope) (args : Array Expr) (child : Fin args.size → Int → Prop) (v : Int) :=
  ∃ book codes group parts, args[0]?.bind catalogName? = some book ∧ books.codes.get = .ok codes ∧
    codes.groupAt? book = some group ∧ Parts group args child parts ∧ Int.ofNat (join parts) = v

theorem value_iff {args : Array Expr} {read : Fin args.size → Except String Int}
    {child : Fin args.size → Int → Prop} (val : ∀ i w, read i = .ok w ↔ child i w) :
    applyMask books path op args read = .ok v ↔ Value books args child v := by
  unfold applyMask Value
  cases args[0]?.bind catalogName? with
  | none => simp [failAt]
  | some book =>
    simp only [bind_result,located,Option.some.injEq,exists_eq_left',exists_and_left]
    apply exists_congr
    intro codes
    apply and_congr_right
    intro _
    cases codes.groupAt? book with
    | none => simp [failAt]
    | some group =>
      simp only [Option.some.injEq,exists_eq_left']
      have choices (m : Nat) := fold_iff (n:=m)
        (fun (i : Fin args.size) n => selected_iff (path:=path) (book:=book)
          (op:=op) (group:=group) (item:=args[i.val]) (mask:=n) (read:=fun _ => read i) (val i))
        (List.finRange args.size).tail 0
      unfold price at choices
      unfold Parts
      simp only [beq_iff_eq]
      split <;> simp only [bind_result,located,whole_iff,choices]
      all_goals
        constructor
        · rintro ⟨n,⟨parts,each,rfl⟩,eq⟩; exact ⟨parts,each,Except.ok.inj eq⟩
        · rintro ⟨parts,each,rfl⟩; exact ⟨_,⟨parts,each,rfl⟩,rfl⟩

private theorem bounded_bit (h : n < 64) : 1 <<< n < UInt64.size := by
  rw [Nat.one_shiftLeft]
  exact Nat.pow_lt_pow_of_lt (by decide) h

private theorem bounded_join (h : Each R items parts) (valid : ∀ item mask, R item mask → mask < UInt64.size) :
    join parts < UInt64.size := by
  have all_ (start : Nat) (bound : start < UInt64.size) : parts.foldl (· ||| ·) start < UInt64.size := by
    induction h generalizing start with
    | nil => exact bound
    | cons hit _ ih => exact ih _ (Nat.or_lt_two_pow (n:=64) bound (valid _ _ hit))
  exact all_ 0 (by decide)

theorem Value.fits (h : Value books args child v) : 0 ≤ v ∧ v < UInt64.size := by
  obtain ⟨_,_,_,parts,_,_,_,each,rfl⟩ := h
  have bound : join parts < UInt64.size := by
    unfold Parts at each
    split at each
    · apply bounded_join each
      rintro row mask ⟨fit,rfl⟩
      exact bounded_bit fit
    · apply bounded_join each
      rintro i mask ⟨key,test,n,_,_,fit,h⟩
      split at h
      · obtain ⟨_,_,rfl⟩ := h
        split <;> first | exact bounded_bit fit | decide
      · rw [←h]; exact bounded_bit fit
  exact ⟨Int.ofNat_nonneg _,Int.ofNat_lt.mpr bound⟩

/-- Repeated positions contribute one bit. -/
theorem join_bits (parts : List Nat) (i : Nat) :
    (join parts).testBit i ↔ ∃ mask ∈ parts, mask.testBit i := by
  have all_ (start : Nat) :
      (parts.foldl (· ||| ·) start).testBit i ↔ start.testBit i ∨ ∃ mask ∈ parts, mask.testBit i := by
    induction parts generalizing start with
    | nil => simp
    | cons key rest ih => simp [ih,or_assoc,Nat.testBit_or]
  simpa [join] using all_ 0

private theorem memberResult {read : Unit → Except String Int} (ok : Result path (read ())) :
    Result path (memberMask path op (price path group book) item read) := by
  unfold memberMask
  split <;> try exact Result.syntaxError _ _
  apply (locatedResult _).bind
  intro n _
  dsimp only
  split
  · apply ok.bind
    intro w _
    dsimp only
    split <;> trivial
  · trivial

theorem result {args : Array Expr} {read : Fin args.size → Except String Int}
    (ok : ∀ i, Result path (read i)) : Result path (applyMask books path op args read) := by
  unfold applyMask
  split <;> try exact Result.syntaxError _ _
  rename_i book _
  apply (locatedResult _).bind
  intro codes _
  dsimp only
  split <;> try exact Result.syntaxError _ _
  rename_i group _
  have all_ (xs : List (Fin args.size)) (start : Nat) :
      Result path (xs.foldlM (fun mask i => do
        return mask ||| (← memberMask path op (price path group book) args[i.val] (fun _ => read i))) start) := by
    induction xs generalizing start with
    | nil => trivial
    | cons i xs ih =>
      rw [List.foldlM_cons,bind_assoc]
      exact (memberResult (ok i)).bind (fun _ _ => ih _)
  split <;> first | exact (locatedResult _).bind (by intros; trivial) | exact (all_ _ _).bind (by intros; trivial)

end ViveProofs.Parser.Layout.Static.Mask
