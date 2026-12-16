-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Sites.Fields
import ViveProofs.Diagnostics.Sites.Segments

/-! The emitted placement stream is exactly the initial field setup
    followed by each input instruction's span in PC order. Relocating
    branch destinations preserves this projection. -/
namespace ViveProofs.Diagnostics.Sites.Fields
open Vive.Core Check.PlaceOperands

private def setup (slots : Array Slot) (site : String) (ops : List Op) : Block :=
  { ops := ops.zipIdx.toArray.map fun (op,i) => .step op (i+1) (i+1)
    lines := (ops.map (line slots site)).toArray }

private theorem listed (slots : Array Slot) (site : String) (ops : List Op) :
    Aligned (setup slots site ops) ∧ rows (setup slots site ops) = ops.map (transfer slots site) := by
  constructor
  · simp [Aligned,setup]
  · have build (i : Nat) : ((ops.zipIdx i).map (fun (op,j) => IR.Instruction.step op (j+1) (j+1))).zipWith
        pair (ops.map (line slots site)) = ops.map (transfer slots site) := by
      induction ops generalizing i with
      | nil => rfl
      | cons x xs ih => exact congrArg (List.cons (transfer slots site x)) (ih (i+1))
    simpa [rows,view,setup] using build 0

theorem initial (plan d slots) : Aligned (Block.initial plan d slots) ∧
    ∃ ops : List Op, rows (Block.initial plan d slots) = ops.map (transfer slots d.location) ∧ Batch plan ops := by
  unfold Block.initial
  have converted (ops : List Op) (emitted : Batch plan ops) :
      Aligned (setup slots d.location ops) ∧ ∃ actions : List Op, rows (setup slots d.location ops) =
        actions.map (transfer slots d.location) ∧ Batch plan actions := by
    obtain ⟨aligned,x⟩ := listed slots d.location ops
    exact ⟨aligned,_,x,emitted⟩
  apply converted
  exact Batch.selected d.args.zipIdx (fun x => x.1.live) Prod.snd false

def slotNames (d : Proc) := (ValueInputs.bodyScope d).slots.toArray

def block (plan : Plan) (scope : ProcedureScope) (d : Proc) (code : Array Instr) (pc : Nat) :=
  fragment plan scope (ValueInputs.bodyScope d) (slotNames d) code[pc]!
    (orderedLine plan (slotNames d) code[pc]! d.body[pc]! (fields? := d.priorityFields?))

theorem assembled (plan scope d code) :
    Adds (Block.initial plan d (slotNames d)) (assemble plan scope d code).1
      ((List.range code.size).flatMap (block plan scope d code)) := by
  simp only [assemble,Std.Range.forIn'_eq_forIn'_range',List.forIn'_pure_yield_eq_foldl,
    Std.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,Id.run,pure_bind]
  rw [List.range_eq_range',← attached]
  apply collect (fun s : MProd Block (Array Nat) => (s.1.ops,s.1.lines)) (before := [])
  · exact .refl (initial plan d (slotNames d)).1
  rintro ⟨b,starts⟩ _ ⟨pc,range⟩ h
  have inside : pc < code.size := by simpa using range
  simp only [block,getElem!_pos code pc inside]
  exact emit h.1 ..

private theorem patch_keeps (starts : Array Nat) (ops : Array Instr) (link : Link) (lines : Array Line) :
    (patch starts ops link).size = ops.size ∧ view (patch starts ops link) lines = view ops lines := by
  obtain ⟨pc,yes,no⟩ := link
  unfold patch
  dsimp only
  split
  · rename_i op y n eq
    exact ⟨by simp,update (by rw [eq]; rfl)⟩
  · rename_i t eq
    exact ⟨by simp,update (by rw [eq]; rfl)⟩
  · exact ⟨rfl,rfl⟩

private theorem patched (links : List Link) (starts : Array Nat) (ops : Array Instr) (lines : Array Line) :
    (links.foldl (patch starts) ops).size = ops.size ∧
      view (links.foldl (patch starts) ops) lines = view ops lines := by
  induction links generalizing ops with
  | nil => exact ⟨rfl,rfl⟩
  | cons h t ih =>
    obtain ⟨s₁,p₁⟩ := patch_keeps starts ops h lines
    obtain ⟨s₂,p₂⟩ := ih (patch starts ops h)
    exact ⟨s₂.trans s₁,p₂.trans p₁⟩

def entry (plan : Plan) (d : Proc) :=
  if plan.products.isEmpty then [] else rows (Block.initial plan d (slotNames d))

def steps (plan : Plan) (scope : ProcedureScope) (d : Proc) (code : Array Instr) (pc : Nat) :=
  if plan.products.isEmpty then [pair code[pc]! d.body[pc]!] else block plan scope d code pc

private theorem listing {code : Array Instr} {lines : Array Line} (aligned : code.size = lines.size) :
    view code lines = (List.range code.size).flatMap (fun pc => [pair code[pc]! lines[pc]!]) := by
  rw [←List.map_eq_flatMap]
  apply List.ext_getElem?
  intro i
  by_cases inside : i < code.size
  · have bound : i < lines.size := aligned ▸ inside
    have hit := get (getElem?_pos code i inside) (getElem?_pos lines i bound)
    simp [hit,inside,getElem!_pos code i inside,getElem!_pos lines i bound]
  · have outside : ¬ i < (view code lines).length := by rwa [length aligned]
    rw [getElem?_neg (view code lines) i outside]
    symm; apply getElem?_neg; simpa using inside

theorem placed (aligned : code.size = d.body.size) (plan : Plan) (scope : ProcedureScope) :
    let out := lower plan scope d code
    out.2.size = out.1.body.size ∧ view out.2 out.1.body =
      entry plan d ++ (List.range code.size).flatMap (steps plan scope d code) := by
  unfold lower steps
  cases skip : plan.products.isEmpty <;> simp only [skip,entry,steps,Bool.false_eq_true,↓reduceIte,List.nil_append]
  · have out := assembled plan scope d code
    cases h : assemble plan scope d code with
    | mk b starts =>
      rw [h] at out
      obtain ⟨count,sites⟩ := patched b.links starts b.ops b.lines
      exact ⟨count.trans out.1,sites.trans out.2⟩
  · exact ⟨aligned,listing aligned⟩

end ViveProofs.Diagnostics.Sites.Fields
