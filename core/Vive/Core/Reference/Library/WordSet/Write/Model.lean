-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Write.Plan

/-! The set has three ordinary insertion successes: an
    existing resident, reuse of a hole or addition in fresh
    capacity. Reservation and exhausted insertion share the
    capacity and allocation decisions. -/
namespace Vive.Core.Reference.Library.WordSet.Write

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

def wanted (b : Bool) (r : Request) := if b then r.has=false ∧ r.t.holes=[] ∧ r.t.top=r.t.cap else within r
def validPath (r : Request) : Path b → Prop
  | .overflow => ¬within r
  | .same => r.has
  | .hole => r.has=false ∧ r.t.holes≠[]
  | .space => r.has=false ∧ r.t.holes=[] ∧ r.t.top<r.t.cap
  | .size => wanted b r ∧ (width b r).ok=false
  | .issue c => wanted b r ∧ (width b r).ok=true ∧ (proposal b r).ok=c
def plan (b : Bool) (r : Request) (need : wanted b r) : {p : Path b // validPath r p} :=
  if h : (width b r).ok then ⟨.issue (proposal b r).ok,by cases b <;> exact ⟨need,h,rfl⟩⟩
  else ⟨.size,by cases b <;> exact ⟨need,Bool.eq_false_iff.mpr h⟩⟩
def reserve (r : Request) : {p : Path false // validPath r p} :=
  if h : within r then plan false r h else ⟨.overflow,h⟩
def insert (r : Request) : {p : Path true // validPath r p} :=
  if h : r.has then ⟨.same,h⟩ else
    let no := Bool.eq_false_iff.mpr h
    if g : r.t.holes≠[] then ⟨.hole,no,g⟩ else
      let nil := Classical.not_not.mp g
      if e : r.t.top<r.t.cap then ⟨.space,no,nil,e⟩ else
        plan true r ⟨no,nil,by have bound : r.t.top≤r.t.cap := r.valid.extent; omega⟩

def choose (b : Bool) (r : Request) : {p : Path b // validPath r p} :=
  match b with | false => reserve r | true => insert r
def path (b) (r) := (choose b r).val
theorem chosen (b r) : validPath r (path b r) := (choose b r).property
abbrev Group (p : Path b) := Sample (path b) p
theorem follows {k : Path b} (x : Group k) : validPath x.val k := by have h := chosen b x.val; rwa [x.property] at h

def initial (b s : Bool) (x : Request) := if s then (proposal b x).t else x.t
def source (k : Path b) (x : Request) := initial b k.issued x
def result (k : Path b) (x : Request) : Rehash.Outcome :=
  let t := source k x
  ⟨k.ok,if k.adds then Supply.table t x.key k.issued else t,if k.issued then (proposal b x).mem else x.mem⟩
def outcome (b) (x : Request) := result (path b x) x
def flag (k : Bool) : UInt64 := if k then 1 else 0
def input (x : Request) := #[some x.t.owner,word x.key,none,none]
def output (k : Path b) (x : Request) :=
  #[some (result k x).t.owner,word x.key,word (flag (!k.ok)),word (flag k.adds)]
def spec (b : Bool) (x : Request) : Call :=
  ⟨input x,x.mem,x.policy,x.t.top,true,output (path b x) x,(outcome b x).mem⟩

end Vive.Core.Reference.Library.WordSet.Write
