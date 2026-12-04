-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Preservation.Operands
import Vive.Core.Check.Bodies

/-! The concrete named graph and pre-allocation resolver both request formals from actual call operands. -/
namespace ViveProofs.Cost.Preservation

open Vive.Core CallFrame

open Vive.Analysis.Reachable

private def request (f : Nat → Bool) : Instr → List Formal
  | .step (.call name _ args _) .. => args.zipIdx.filterMap fun (i,j) => if f i then some (name,j) else none
  | _ => []

private theorem limit (name : String) (ins : Instr) : (request f ins).length ≤ (slots name ins).length := by
  unfold request slots
  split
  · rw [List.length_map]
    exact List.length_filterMap_le ..
  · exact Nat.zero_le _

private theorem forwarded (name : String) (code : Array Instr) (f : Nat → Bool) :
    (forwards code f).length ≤ (operands (name,code)).length := by
  change (code.toList.flatMap (request f)).length ≤ (code.toList.flatMap (slots name)).length
  induction code.toList with
  | nil => simp
  | cons ins _ ih =>
    simp only [List.flatMap_cons,List.length_append]
    exact Nat.add_le_add (limit name ins) ih

private theorem size (name : String) (code : Array Instr) : (demands code).length ≤ (operands (name,code)).length := by
  simp only [demands]
  split <;> first | exact Nat.zero_le _ | exact forwarded ..

private theorem seeds (xs : List α) (header : α → String × Array Instr) (needed : α → List Formal)
    (ok : ∀ a ∈ xs, needed a = [] ∨ needed a = demands (header a).2) :
    xs.flatMap needed ⊆ (uses (xs.map header)).map Prod.snd ∧
    (xs.flatMap needed).length ≤ (uses (xs.map header)).length := by
  induction xs with
  | nil => simp [uses]
  | cons x xs ih =>
    obtain ⟨h,tail_⟩ := List.forall_mem_cons.mp ok
    obtain ⟨part,small⟩ := ih tail_
    have vars : needed x ⊆ (operands (header x)).map Prod.snd ∧ (needed x).length ≤ (operands (header x)).length := by
      rcases h with none_|asked
      · rw [none_]; simp
      rw [asked]
      exact ⟨fun _ m => requested (header x).1 m,size (header x).1 (header x).2⟩
    change (needed x ++ xs.flatMap needed) ⊆ ((operands (header x) ++ uses (xs.map header)).map Prod.snd) ∧
      (needed x ++ xs.flatMap needed).length ≤ (operands (header x) ++ uses (xs.map header)).length
    rw [List.map_append,List.length_append,List.length_append]
    refine ⟨fun _ m=>List.mem_append.mpr ?_,Nat.add_le_add vars.2 small⟩
    exact (List.mem_append.mp m).imp (fun v=>vars.1 v) (fun v=>part v)

def published (p : Checked) : Rows := p.procs.map fun q=>(q.decl.name,q.code)

theorem emitted (p : Checked) : Input (bodies p) (p.procs.flatMap fun q=>demands q.code) (published p) := by
  obtain ⟨sub_,sz⟩ := seeds p.procs (fun q=>(q.decl.name,q.code)) (fun q=>demands q.code) (fun _ _=>Or.inr rfl)
  refine ⟨?_,sub_,sz⟩
  intro n code hit
  obtain ⟨q,got,rfl⟩ := body_of hit
  have is_ := List.find?_some got
  have name : q.decl.name = n := beq_iff_eq.mp is_
  exact List.mem_map.mpr ⟨q,List.mem_of_find?_eq_some got,by simp [name]⟩

private theorem inserted {m : Std.HashMap String α} {es : List (String × α)}
    (got : (m.insertMany es)[k]? = some a) : (k,a) ∈ es ∨ m[k]? = some a := by
  induction es generalizing m with
  | nil => exact .inr (by simpa using got)
  | cons e es ih =>
    obtain ⟨n,v⟩ := e
    rw [Std.HashMap.insertMany_cons] at got
    rcases ih got with prior|h
    · exact .inl (List.mem_cons_of_mem _ prior)
    rw [Std.HashMap.getElem?_insert] at h
    by_cases eq : n = k
    · subst n; obtain rfl : v = a := by simpa using h
      exact .inl List.mem_cons_self
    · exact .inr (by simpa [eq] using h)

private theorem listed {es : List (String × α)} (got : (Std.HashMap.ofList es)[k]? = some a) : (k,a) ∈ es := by
  exact (inserted (m:={}) (es:=es) got).resolve_right (by simp)

abbrev Table := List Admission.Body

def original (ms : MethodTable) (xs : Table) : Bodies :=
  let byName := Std.HashMap.ofList (xs.map fun b=>(b.decl.name,b.decl,b.code))
  fun n => byName[n]?.bind fun (d,code) => body? ms d code

def candidates (xs : Table) : Rows := xs.map fun b=>(b.decl.name,b.code)

def requirements (xs : Table) := ∀ b ∈ xs, b.needs = [] ∨ b.needs = demands b.code

theorem initial_plan (ms : MethodTable) (ok : requirements xs) :
    Input (original ms xs) (xs.flatMap Admission.Body.needs) (candidates xs) := by
  obtain ⟨need,len⟩ := seeds xs (fun b=>(b.decl.name,b.code)) Admission.Body.needs ok
  refine ⟨?_,need,len⟩
  intro n code hit
  obtain ⟨⟨d,cs⟩,found,same⟩ := Option.bind_eq_some.mp hit
  change body? ms d cs = some code at same
  have eq : cs = code := by unfold body? at same; split at same <;> first | contradiction | exact Option.some.inj same
  have pair := listed found
  obtain ⟨b,mem,e⟩ := List.mem_map.mp pair
  obtain ⟨s,proj⟩ := Prod.mk.inj e
  have dest := (Prod.mk.inj proj).2.trans eq
  exact List.mem_map.mpr ⟨b,mem,Prod.ext s dest⟩

def prepared (c : Admission.Bodies) := c.resolved.filterMap Except.toOption

private theorem optional (b : Bool) (xs : List α) : (if b then xs else []) = [] ∨ (if b then xs else []) = xs := by
  cases b <;> simp

theorem analyzed : requirements (prepared (Admission.prepareBodies p locals scope methods imported)) := by
  intro b member
  obtain ⟨x,mem,eq⟩ := List.mem_filterMap.mp member
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp mem
  cases y <;> try contradiction
  cases eq
  exact optional _ _

end ViveProofs.Cost.Preservation
