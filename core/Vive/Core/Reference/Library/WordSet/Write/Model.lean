-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Write.Plan

/-! The set has three ordinary insertion successes: an
    existing resident, reuse of a hole or addition in fresh
    capacity. Reservation and exhausted insertion share the
    capacity and allocation decisions. -/
namespace Vive.Core.Reference.Library.WordSet.Write
variable {K : Type} [Key K] [QueryKey K] [DecidableEq K]

open Adapter
inductive Path : Bool → Type
  | overflow : Path false
  | same : Path true
  | hole : Path true
  | space : Path true
  | size : Path b
  | issue (ok : Bool) : Path b

def Path.ok : Path b → Bool | .overflow | .size => false | .issue c => c | _ => true
def Path.issued : Path b → Bool | .issue _ => true | _ => false
def Path.ready : Path b → Bool | .size | .issue _ => true | .overflow | .same | .hole | .space => false
def Path.adds : Path b → Bool | .hole | .space => true | .issue c => b && c | _ => false
def Path.carry : Path b → Bool | .overflow => true | _ => false
def Path.dup : Path b → Bool | .same => true | _ => false
def Path.reuse : Path b → Bool | .hole => true | _ => false
def all : (b : Bool) → List (Path b)
  | true => [.same,.hole,.space,.size,.issue true,.issue false]
  | false => [.overflow,.size,.issue true,.issue false]
theorem covers (b) (k : Path b) : k∈all b := by cases b <;> cases k <;> simp [all]

def wanted (b : Bool) (r : Request K) := if b then r.has=false ∧ r.t.holes=[] ∧ r.t.top=r.t.cap else within r
def validPath (r : Request K) : Path b → Prop
  | .overflow => ¬within r
  | .same => r.has
  | .hole => r.has=false ∧ r.t.holes≠[]
  | .space => r.has=false ∧ r.t.holes=[] ∧ r.t.top<r.t.cap
  | .size => wanted b r ∧ (width b r).ok=false
  | .issue c => wanted b r ∧ (width b r).ok=true ∧ (proposal b r).ok=c
def plan (b : Bool) (r : Request K) (need : wanted b r) : {p : Path b // validPath r p} :=
  if h : (width b r).ok then ⟨.issue (proposal b r).ok,by cases b <;> exact ⟨need,h,rfl⟩⟩
  else ⟨.size,by cases b <;> exact ⟨need,Bool.eq_false_iff.mpr h⟩⟩
def reserve (r : Request K) : {p : Path false // validPath r p} :=
  if h : within r then plan false r h else ⟨.overflow,h⟩
def insert (r : Request K) : {p : Path true // validPath r p} :=
  if h : r.has then ⟨.same,h⟩ else
    let no := Bool.eq_false_iff.mpr h
    if g : r.t.holes≠[] then ⟨.hole,no,g⟩ else
      let nil := Classical.not_not.mp g
      if e : r.t.top<r.t.cap then ⟨.space,no,nil,e⟩ else
        plan true r ⟨no,nil,by have bound : r.t.top≤r.t.cap := r.valid.extent; omega⟩

def choose (b : Bool) (r : Request K) : {p : Path b // validPath r p} :=
  match b with | false => reserve r | true => insert r
def path (b) (r : Request K) := (choose b r).val
theorem chosen (b) (r : Request K) : validPath r (path b r) := (choose b r).property
variable (K) in
abbrev Group (p : Path b) := Sample (path (K:=K) b) p
theorem follows {k : Path b} (x : Group K k) : validPath x.val k := by have h := chosen b x.val; rwa [x.property] at h

def initial (b s : Bool) (x : Request K) := if s then (proposal b x).t else x.t
def source (k : Path b) (x : Request K) := initial b k.issued x
def result (k : Path b) (x : Request K) : Rehash.Outcome K :=
  let t := source k x
  ⟨k.ok,if k.adds then Supply.table t x.key k.issued else t,if k.issued then (proposal b x).mem else x.mem⟩
def outcome (b) (x : Request K) := result (path b x) x
def flag (k : Bool) : UInt64 := if k then 1 else 0
def argument (insert : Bool) (x : Request K) :=
  if insert then WordDeque.Resident.value x.query else .word x.additional
def units (insert : Bool) (x : Request K) :=
  let move := Rehash.work x.t.slots
  if insert then max x.work move else move
theorem word_units (insert : Bool) (x : Request) : units insert x=x.t.top := by
  unfold units;rw [Rehash.word_work]
  cases insert
  · rfl
  · exact Nat.max_eq_right x.toRequest.word_bound
def updates (insert : Bool) (x : Request K) := insert && (outcome insert x).ok && !x.has
def accepts (insert discard fresh space : Bool) := if insert && !discard then fresh else space
def slots (insert discard ok : Bool) (vacant table offer answer : α) :=
  let arg := if insert && ok then vacant else offer
  if insert && discard then #[table,arg,if ok then answer else vacant] else #[table,arg]

def after (discard : Bool) (k : Path b) (x : Request K) :=
  if discard && k.dup then release (WordDeque.Resident.value x.query) x.mem else (result k x).mem
def spec (insert discard : Bool) (x : Request K) : Call :=
  let k := path insert x
  let fresh := updates insert x
  let ok := accepts insert discard fresh (outcome insert x).ok
  let frame t b := slots insert discard b none (some t) (some (argument insert x)) (word (flag fresh))
  ⟨frame x.t.owner false,x.mem,x.policy,units insert x,ok,frame (result k x).t.owner ok,after discard k x⟩

end Vive.Core.Reference.Library.WordSet.Write
