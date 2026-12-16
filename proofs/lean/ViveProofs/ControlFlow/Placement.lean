-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.PlaceOperands.Lower
import ViveProofs.ControlFlow.Spans

/-! Place lowering inserts a linear run before a whole-product operation
    and an optional run on each of its edges. Original destinations
    are relocated through the table of starts. -/
namespace ViveProofs.ControlFlow.Placement

open Vive.Core Check.PlaceOperands

def Address (n size : Nat) : Target → Prop
  | .original pc => pc < n
  | .inserted pc => pc < size

theorem Address.extend (ok : Address n size a) (more : size ≤ m) : Address n m a := by
  cases a <;> simp_all [Address]; omega

def LinkFits (n size : Nat) (e : Link) := e.1 < size ∧ Address n size e.2.1 ∧ Address n size e.2.2

theorem LinkFits.extend (ok : LinkFits n size e) (more : size ≤ m) : LinkFits n m e :=
  ⟨Nat.lt_of_lt_of_le ok.1 more,ok.2.1.extend more,ok.2.2.extend more⟩

/-- An unpatched target field is either from the original graph or a
    fallthrough to the next PC. The latter can temporarily point one
    instruction beyond the current end. -/
structure Built (n : Nat) (b : Block) : Prop where
  raw : ∀ (i : Nat) ins, b.ops[i]? = some ins → Within (max n (i+2)) ins
  links : ∀ l ∈ b.links, LinkFits n b.ops.size l
  width : b.lines.size = b.ops.size

/-- The last instruction of a complete span has original targets or
    a link which will patch its trailing fallthrough. -/
def Ends (n : Nat) (b : Block) :=
  ∀ (i : Nat) ins, b.ops[i]? = some ins → i+1 = b.ops.size → Within n ins ∨ i ∈ b.links.map Prod.fst

private theorem listed (n) (items : List Op) (source : Op → Line) : Built n {
    ops := items.zipIdx.toArray.map fun (op,i) => .step op (i+1) (i+1), lines := (items.map source).toArray } := by
  refine ⟨?_,by simp,by simp⟩
  intro i ins found
  obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp found
  simp [Within]; omega

theorem initial (n : Nat) : Built n (Block.initial plan d slots) := listed n _ _

private theorem Built.append (ok : Built n b) (good : Within (max n (b.ops.size+2)) ins) :
    Built n (b.append ins line) := by
  refine ⟨?_,?_,by simp [Block.append,ok.width]⟩
  · intro i op found
    by_cases last : i = b.ops.size
    · subst i
      have eq : op = ins := by simpa [Block.append] using found.symm
      exact eq ▸ good
    exact ok.raw i op (by simpa [Block.append,Array.getElem?_push,last] using found)
  · intro e hit
    exact (ok.links _ hit).extend (by simp [Block.append])

private theorem appended {b : Block} (ok : Within n ins) : Ends n (b.append ins line) := by
  intro i op found last
  have eq : i = b.ops.size := by simpa [Block.append] using last
  subst i
  have h : op = ins := by simpa [Block.append] using found.symm
  exact .inl (h ▸ ok)

private theorem linear (ops : List Op) (ok : Built n b) :
    let more := b.linear ops slots loc
    Built n more ∧ more.ops.size = b.ops.size + ops.length := by
  induction ops generalizing b with
  | nil => exact ⟨ok,rfl⟩
  | cons op rest ih =>
    have next (line) : Built n (b.append (.step op (b.ops.size+1) (b.ops.size+1)) line) :=
      ok.append (by simp [Within]; omega)
    unfold Block.linear
    rw [List.foldl_cons]
    refine ⟨(ih (next _)).1,?_⟩
    have count (line) := (ih (next line)).2
    unfold Block.linear at count
    rw [count]
    simp [Block.append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem Built.link (ok : Built n b) (valid : LinkFits n b.ops.size l) :
    Built n {b with links := l :: b.links} :=
  ⟨ok.raw,List.forall_mem_cons.mpr ⟨valid,ok.links⟩,ok.width⟩

private theorem Ends.link (end_ : Ends n b) : Ends n {b with links := l :: b.links} := by
  intro i op hit last
  exact (end_ i op hit last).imp_right (fun h => List.mem_cons_of_mem _ h)

private theorem patched {b : Block} (l : Link) (last : l.1+1 = b.ops.size) : Ends n {b with links := l :: b.links} := by
  intro i _ _ eq
  change i+1 = b.ops.size at eq
  right
  simp [show i = l.1 by omega]

private theorem edge (ops : List Op) (ok : Built n b) (last : Ends n b) (target : dst < n) :
    let next := b.edge ops dst slots loc
    let out := next.2
    b.ops.size ≤ out.ops.size ∧ Address n out.ops.size next.1 ∧ Built n out ∧ Ends n out := by
  unfold Block.edge
  split
  · exact ⟨Nat.le_refl _,target,ok,last⟩
  · rename_i nonempty
    obtain ⟨body,size⟩ := linear (slots := slots) (loc := loc) ops ok
    have pos : 0 < ops.length := by cases ops <;> simp_all
    have len : b.ops.size < (b.linear ops slots loc).ops.size := by omega
    have link : (b.linear ops slots loc).ops.size - 1 + 1 = (b.linear ops slots loc).ops.size := by omega
    refine ⟨Nat.le_of_lt len,len,body.link ⟨?_,target,target⟩,patched _ link⟩
    dsimp only
    omega

private structure Span (n begin : Nat) (b : Block) : Prop where
  grew : begin < b.ops.size
  built : Built n b
  closed : Ends n b

private theorem Span.link (h : Span n i b) (a : Address n b.ops.size yes) (c : Address n b.ops.size no) :
    Span n i {b with links := (i,yes,no) :: b.links} :=
  ⟨h.grew,h.built.link ⟨h.grew,a,c⟩,h.closed.link⟩

private theorem Span.begin (le : earlier ≤ i) (h : Span n i b) : Span n earlier b :=
  ⟨Nat.lt_of_le_of_lt le h.grew,h.built,h.closed⟩

private theorem Span.edge (h : Span n i b) (target : dst < n) (ops : List Op) (slots loc) :
    let out := b.edge ops dst slots loc
    Span n i out.2 ∧ Address n out.2.ops.size out.1 ∧ b.ops.size ≤ out.2.ops.size := by
  obtain ⟨le,addr,built,closed⟩ := Placement.edge (slots := slots) (loc := loc) ops h.built h.closed target
  exact ⟨⟨Nat.lt_of_lt_of_le h.grew le,built,closed⟩,addr,le⟩

private theorem span (ok : Built n b) (fits : Within n ins) :
    Span n b.ops.size (b.span slots ins line ops arms) := by
  let prior := b.linear ops slots line.location
  let head := prior.append ins line
  obtain ⟨before,size⟩ := linear (slots := slots) (loc := line.location) ops ok
  have first : Span n prior.ops.size head :=
    ⟨by simp [head,Block.append], before.append (fits.le (Nat.le_max_left ..)), appended fits⟩
  apply Span.begin (i := prior.ops.size) (by rw [size]; omega)
  cases ins with
  | ret | fault => exact first
  | jump k => exact first.link fits fits
  | step op yes no =>
    let x := head.edge (arms true) yes slots line.location
    let y := if op.canTakeFailure then x.2.edge (arms false) no slots line.location else x
    obtain ⟨builtX,validX,_⟩ := first.edge fits.1 (arms true) slots line.location
    have okY : Span n prior.ops.size y.2 ∧ Address n y.2.ops.size y.1 ∧ x.2.ops.size ≤ y.2.ops.size := by
      unfold y
      split
      · exact builtX.edge fits.2 (arms false) slots line.location
      · exact ⟨builtX,validX,Nat.le_refl _⟩
    exact okY.1.link (validX.extend okY.2.2) okY.2.1

private theorem emit (ok : Built n b) (fits : Within n ins) :
    Span n b.ops.size (b.emit plan scope frame slots ins line) := by
  unfold Block.emit
  exact span ok fits

structure Layout (n count : Nat) (block : Block) (starts : Array Nat) : Prop where
  built : Built n block
  ends : 0 < count → Ends n block
  starts : Starts starts count block.ops.size

private abbrev State := MProd Block (Array Nat)

private theorem fold {xs : List α} {step : State → α → State} {init : State}
    (first : Layout n count init.1 init.2) (last : count + xs.length = n)
    (one : ∀ (v : State) i x, Layout n i v.1 v.2 → Layout n (i+1) (step v x).1 (step v x).2) :
    let out := xs.foldl step init
    Layout n n out.1 out.2 := by
  induction xs generalizing init count with
  | nil => simpa [← last] using first
  | cons x xs ih =>
    apply ih (one init count x first)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using last

theorem assembled (input : Graph code) :
    let out := assemble plan scope d code
    Layout code.size code.size out.1 out.2 := by
  simp only [assemble,Std.Range.forIn'_eq_forIn'_range',List.forIn'_pure_yield_eq_foldl,
    Std.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,Id.run,pure_bind]
  apply fold (count := 0)
  · exact ⟨initial _,by omega,Starts.empty _⟩
  · simp
  · rintro ⟨b,starts⟩ i ⟨pc,range⟩ current
    have bound : pc < code.size := by simpa using range
    let frame := ValueInputs.bodyScope d
    have shape := input.edges code[pc] (Array.getElem_mem bound)
    have progressed := emit (plan := plan) (scope := scope) (frame := frame) (slots := frame.slots.toArray)
      (line := orderedLine plan frame.slots.toArray code[pc] d.body[pc]! (fields? := d.priorityFields?)) current.built shape
    exact ⟨progressed.built,fun _ => progressed.closed,current.starts.push progressed.grew⟩

end ViveProofs.ControlFlow.Placement
