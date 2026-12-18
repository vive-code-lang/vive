-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Slices.Keys

namespace ViveProofs.Libraries.Slices

open Vive.Core Reference Library IndexedSort

namespace Contains

def scanCode (locate : Bool) (equal : String) : List Instr :=
  [.step (.len 4 0) 1 1,
   .step (.set 6 (.lit 0)) 2 2,
   .step (.cmp .lt (.reg 6) (.reg 4)) 3 12,
   .step (.set 5 (.reg 6)) 4 4,
   .step (.borrowCell 7 0 (.reg 6)) 5 14,
   .step (.set 3 (.lit 1)) 6 6,
   .step (.call equal [] [7, 1, 3] []) 15 15,
   .step (.cmp .eq (.reg 3) (.lit 1)) 8 10,
   .step (if locate then .inject 2 1 [5] else .scalar 2 (.boolSet true)) 9 9,
   .ret true,
   .step (.bin .add 6 (.reg 6) (.lit 1)) 11 11,
   .jump 2,
   .step (if locate then .inject 2 0 [] else .scalar 2 (.boolSet false)) 13 13,
   .ret true,
   .ret false,
   .step (.endLoans [7]) 7 7]

abbrev code := scanCode false
abbrev Search := Keyed .equality (scanCode true) 5
-- Module qualification changes the nominal identifier. Read the actual tag
-- order and specialized payload before interpreting the index result.
def positions (rs : List Record) (ty : Ty) : List (List Ty) :=
  rs.filterMap fun r =>
    if r.cases == [("None",0),("Some",1)] && r.params.length == 1 &&
        (r.fieldsAt [.word]).map (·.ty) == [Ty.word] then
      some [.slice ty,.ref ty,.named r.name [.word]]
    else none

def search? (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) : Option (Search rs p q ty) := do
  guard (q.decl.args.map (·.ty) ∈ positions rs ty)
  Keyed.inspect .equality (scanCode true) 5 6 rs p q ty

abbrev Worker := Keyed .equality code 5
def inspect := Keyed.inspect .equality code 5 6

def args (v : View) (item : Value) (out : Option Value) := #[v.slot,ref item,out]

def Member (k : StructuralKeys.Plan) (v : View) (item : Value) := ∃ i, i < v.n ∧ k.same (v.read i) item

theorem member_iff (all : v.Valid k) (one : k.Ready item) :
    Member k v item ↔ ∃ i, i < v.n ∧ k.stream (v.read i) = k.stream item := by
  constructor
  · rintro ⟨i,low,eq⟩
    exact ⟨i,low,(StructuralKeys.Plan.stream_iff (all i low) one).mpr eq⟩
  · rintro ⟨i,low,eq⟩
    exact ⟨i,low,(StructuralKeys.Plan.stream_iff (all i low) one).mp eq⟩

def First (k : StructuralKeys.Plan) (v : View) (x : Value) : Option Nat → Prop
  | none => ¬Member k v x
  | some i => i < v.n ∧ k.same (v.read i) x ∧ ∀ j < i, ¬k.same (v.read j) x

def indexValue : Option Nat → Option Value
  | none => some (.record [.word 0])
  | some i => some (.record [.word 1,.word i.toUInt64])

def position (k : StructuralKeys.Plan) (v : View) (x : Value) (m : Memory) : Post := fun ok out t =>
  ∃ i, ok = true ∧ out = args v x (indexValue i) ∧ t = m ∧ First k v x i

private def result (locate : Bool) (k : StructuralKeys.Plan) (v : View) (x : Value) (m : Memory) :=
  if locate then position k v x m else decision (args v x) m (Member k v x)

private def state (v : View) (x : Value) (i : Nat) (s : Bank) :=
  (((((s.set 0 v.slot).set 1 (ref x)).set 2 none).set 7 none).set 4 (reg v.n)).set 6 (reg i)

variable {v : View} {locate : Bool} (g : Keyed .equality (scanCode locate) 5 rs p q ty) (valid : v.Valid g.key) (ready : g.key.Ready x)

include valid ready in
private theorem loop (i : Nat) (bound : i ≤ v.n) (miss : ∀ j, j < i → ¬g.key.same (v.read j) x) (s : Bank) :
    At p pol q 8 2 m (state v x i s) (result locate g.key v x m) := by
  let b := g.body
  refine At.lt (b.site 2) (Nat.lt_of_le_of_lt bound v.sized) v.sized rfl rfl ?_ ?_
  · intro inside
    refine At.set (b.site 3) i.toUInt64 rfl ?_
    refine fetch (b.site 4) inside rfl rfl ?_
    refine At.set (b.site 5) 1 rfl ?_
    refine g.invoke (b.site 6) (valid i inside) ready rfl (fun _ => rfl) ?_
    intro r cmp
    let t := ((state v x i s).put 5 i.toUInt64).put 3 r
    refine At.advance (b.site 15) (t := t) rfl ?_
    refine At.eq (b.site 7) r rfl ?_ ?_
    · intro hit
      have found : Member g.key v x := ⟨i,inside,cmp.tied.mp hit⟩
      cases locate
      · refine At.write (b.site 8) 2 1 rfl ?_
        exact At.finish (b.site 9) (args v x (word 1)) rfl ⟨true,rfl,rfl,rfl,by simp [found]⟩
      · refine At.advance (b.site 8) (t := (t.set 5 none).set 2 (indexValue (some i))) rfl ?_
        exact At.finish (b.site 9) (args v x (indexValue (some i))) rfl
          ⟨some i,rfl,rfl,rfl,inside,cmp.tied.mp hit,miss⟩
    · intro ne
      have more : ∀ j, j < i+1 → ¬g.key.same (v.read j) x := by
        intro j low
        by_cases eq : j = i
        · subst j; exact fun h => ne (cmp.tied.mpr h)
        · exact miss j (by omega)
      refine At.bin (b.site 10) (inc i) rfl (At.jump (b.site 11) ?_)
      exact At.rebase (loop (i+1) inside more) rfl
  · intro done
    have none_ : ¬Member g.key v x := by rintro ⟨j,lt,eq⟩; exact miss j (by omega) eq
    cases locate
    · refine At.write (b.site 12) 2 0 rfl ?_
      exact At.finish (b.site 13) (args v x (word 0)) rfl ⟨false,rfl,rfl,rfl,by simp [none_]⟩
    · refine At.advance (b.site 12) (t := (state v x i s).set 2 (indexValue none)) rfl ?_
      exact At.finish (b.site 13) (args v x (indexValue none)) rfl ⟨none,rfl,rfl,rfl,none_⟩
termination_by v.n-i

include valid ready in
private theorem scan : Produces p pol (Machine.frame q (args v x none)) m (result locate g.key v x m) := by
  let s := (Bank.empty.set 0 v.slot).set 1 (ref x)
  refine Produces.start g.body (s := s) (n := 8) ?_ rfl
  refine length (g.body.site 0) (v := v) rfl ?_
  refine At.set (g.body.site 1) 0 rfl ?_
  exact At.rebase (loop g valid ready 0 (by omega) (by omega)) rfl

theorem run (w : Worker rs p q ty) (live : v.Valid w.key) (needle : w.key.Ready x) :
    Decides p pol q m (args v x) (Member w.key v x) :=
  decideResult (scan w live needle)

theorem find (w : Search rs p q ty) (live : v.Valid w.key) (needle : w.key.Ready x) :
    Produces p pol (Machine.frame q (args v x none)) m (position w.key v x m) :=
  scan w live needle

end Contains

end ViveProofs.Libraries.Slices
