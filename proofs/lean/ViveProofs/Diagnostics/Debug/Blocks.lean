-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.WorkerBlocks
import ViveProofs.Diagnostics.Debug.Rendering

/-! VC-018. The normal block stream omits PCs inside a compiled
    parallel region. Its remaining PCs stay in code order. Each
    alternative emitted by the optimizer carries the PC's marker. -/
namespace ViveProofs.Diagnostics.Debug.Blocks
open Vive.Core Native
open Rendering
open Vive.C (Statement)

def marker (e : Emitter) (pc : Nat) := e.directive e.proc.decl.body[pc]!.location

def site (e : Emitter) (pc : Nat) (s : Statement) :=
  ∀ flags, ∃ block, pick flags s = .located (marker e pc) block

theorem atPC (enabled : e.debugInfo = some debug) : site e pc (e.atPC pc block) := by
  intro flags
  exact ⟨block,by simp [Emitter.atPC,enabled,pick,marker]⟩

/-- Pair source PCs and emitted blocks by position. -/
inductive Positions (e : Emitter) : List Nat → List Statement → Prop
  | nil : Positions e [] []
  | cons (here : site e pc s) (rest : Positions e pcs ss) : Positions e (pc::pcs) (s::ss)

def covered (sites : List Parallel.Site) (i : Nat) := sites.any (·.inside i)

def indices (sites : List Parallel.Site) (code : List (Instr × Nat)) :=
  (code.map Prod.snd).filter (!covered sites ·)

private def action (e : Emitter) (sites : List Parallel.Site) (view : σ → Array Statement)
    (i : Nat) (old : σ) (step : ForInStep σ) :=
  ∃ next, step = .yield next ∧
    if covered sites i then view next = view old
    else ∃ s, site e i s ∧ view next = (view old).push s

private theorem collect {σ : Type} (view : σ → Array Statement) (code : List (Instr × Nat))
    (initial : σ) {state : σ} {read : Instr × Nat → σ → Result (ForInStep σ)}
    (done : forIn code initial read = .ok state)
    (push : ∀ ins i x y, read (ins,i) x = .ok y → action e sites view i x y) :
    ∃ extra, (view state).toList = (view initial).toList ++ extra ∧ Positions e (indices sites code) extra := by
  induction code generalizing initial with
  | nil => cases done; exact ⟨[],by simp,.nil⟩
  | cons p rest ih =>
    obtain ⟨ins,pc⟩ := p
    rw [List.forIn_cons] at done
    obtain ⟨_,read_,tail⟩ := Result.bind_ok done
    obtain ⟨cur,rfl,added⟩ := push _ _ _ _ read_
    obtain ⟨extra,rows,spec⟩ := ih cur tail
    by_cases skip : covered sites pc
    · simp only [if_pos skip] at added
      exact ⟨extra,by rw [rows,added],by simpa [indices,skip] using spec⟩
    · simp only [if_neg skip] at added
      obtain ⟨s,at_,eq⟩ := added
      exact ⟨s::extra,by simp [rows,eq],by simpa [indices,skip] using Positions.cons at_ spec⟩

theorem placed {e : Emitter} {selected : Loops.Selection e.proc e.storedWords} (enabled : e.debugInfo = some info)
    (ran : e.bodyCode code sites plans mode selected = .ok body) :
    Positions e (indices sites code) body.blocks := by
  unfold Emitter.bodyCode at ran
  obtain ⟨start,_,ran⟩ := Result.bind_ok ran
  obtain ⟨after,loop,ran⟩ := Result.bind_ok ran
  obtain ⟨_,_,ran⟩ := Result.bind_ok ran
  obtain ⟨_,_,ran⟩ := Result.bind_ok ran
  cases Except.ok.inj ran
  have values := collect (e := e) (sites := sites) MProd.fst code _ loop
  suffices ∃ extra, after.fst.toList = [].append extra ∧ Positions e (indices sites code) extra by
    obtain ⟨extra,same,claims⟩ := this
    change Positions e _ after.fst.toList
    simpa [same] using claims
  apply values
  intro ins pc prev next done
  unfold action covered
  dsimp only at done
  by_cases reserved : sites.any (·.inside pc)
  · simp only [if_pos reserved] at done ⊢
    cases Except.ok.inj done
    exact ⟨_,rfl,rfl⟩
  simp only [if_neg reserved,pure_bind] at done ⊢
  obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok done
  cases Except.ok.inj done
  exact ⟨_,rfl,_,atPC enabled,rfl⟩

private def either (test : String) (x y : Statement) := if x == y then x else Statement.target test x y

private theorem alternatives (x : site e pc left) (y : site e pc right) :
    site e pc (either test left right) := by
  intro flags
  unfold either
  split
  · exact x flags
  simp only [pick]
  split
  · exact x flags
  · exact y flags

private theorem zip (x : Positions e pcs left) (y : Positions e pcs right) :
    Positions e pcs (left.zipWith (either test) right) := by
  induction x generalizing right with
  | nil => cases y; exact .nil
  | cons head tail ih =>
    cases y with
    | cons other rest => exact .cons (alternatives head other) (ih rest)

theorem under {a b : WorkerCode} (x : Positions e pcs a.blocks) (y : Positions e pcs b.blocks) :
    Positions e pcs (a.under test b).blocks := zip x y

theorem Positions.length (h : Positions e pcs blocks) : pcs.length = blocks.length := by
  induction h <;> simp_all

theorem Positions.lookup {i : Nat} (h : Positions e pcs blocks) (hit : pcs[i]? = some pc) :
    ∃ stmt, blocks[i]? = some stmt ∧ site e pc stmt := by
  induction h generalizing i with
  | nil => simp at hit
  | cons active rest ih =>
    cases i with
    | zero => cases hit; exact ⟨_,rfl,active⟩
    | succ i => exact ih hit

theorem Positions.item (h : Positions e pcs blocks) (hit : pc ∈ pcs) :
    ∃ stmt ∈ blocks, site e pc stmt := by
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp hit
  obtain ⟨stmt,at_,here⟩ := h.lookup get
  exact ⟨stmt,List.mem_of_getElem? at_,here⟩

theorem member (hit : (ins,pc) ∈ code) (visible : covered sites pc = false) : pc ∈ indices sites code := by
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hit,rfl⟩,by simp [visible]⟩

end ViveProofs.Diagnostics.Debug.Blocks
