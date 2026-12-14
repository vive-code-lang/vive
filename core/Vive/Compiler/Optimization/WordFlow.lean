-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Words
import Vive.Compiler.Optimization.LoanFlow
import Vive.Compiler.Optimization.FieldWords

/-! An equality at a local instruction may originate from a successful
comparison, a folded value or a preserved actual parameter. Validate the
join and every possible incoming edge before using those equalities. -/

namespace Vive.Compiler.Optimization.WordFlow
open Core Reference Correspondence.Frame
open Flow (survives keeps scheduled)
open Analysis.WordFacts (foldCmp)

/-- A comparison also constrains a previously copied value, even if
the tested register is immediately dropped. -/
private def extend (facts : Homes.Facts) (i : Nat) (k : Arg) :=
  facts.foldr (fun (d,a) saved => if a = .reg i then saved.insert (d,k) else saved) (Homes.remember facts i k)

private theorem extended (valid : Homes.Holds facts s) (eq : liveAt s i = Homes.meaning s k) :
    Homes.Holds (extend facts i k) s := by
  let add := fun (p : Nat × Arg) (saved : Homes.Facts) => if p.2 = .reg i then saved.insert (p.1,k) else saved
  have collect {xs : Homes.Facts} (known : Homes.Holds xs s) : Homes.Holds (xs.foldr add (Homes.remember facts i k)) s := by
    induction xs with
    | nil => exact Homes.remembered valid eq
    | cons p rest ih =>
      obtain ⟨value,tail⟩ := List.forall_mem_cons.mp known
      simp only [List.foldr_cons,add]
      split
      · rename_i link
        rw [link] at value
        intro pair mem
        rcases List.mem_insert_iff.mp mem with rfl | previous
        · exact value.trans eq
        · exact ih tail _ previous
      · exact ih tail
  exact collect valid

private def equate (facts : Homes.Facts) (a b : Arg) :=
  if a = b then facts else
  match a,b with
  | .reg i,k | k,.reg i => extend facts i k
  | _,_ => facts

private theorem meaning (h : readArg s arg = .ok w) : Homes.meaning s arg = .ok (.word w) := by
  cases arg with
  | lit => cases h; rfl
  | reg i =>
    obtain ⟨v,read,tag⟩ := Result.bind_ok h
    cases v <;> cases tag
    exact read

private theorem equated (valid : Homes.Holds kept s) (eq : Homes.meaning s a = Homes.meaning s b) :
    Homes.Holds (equate kept a b) s := by
  unfold equate
  split <;> try exact valid
  split <;> first | exact valid | exact extended valid eq | exact extended valid eq.symm

private def outside (src dst : Nat) : Arg → Bool
  | .reg i => src != i && dst != i
  | .lit _ => true

private def remember (size : Nat) (old : Homes.Facts) (op : Op) (ok : Bool) (saved : Homes.Facts) :=
  match op with
  | .move src d =>
    let from_ := Homes.original old (.reg src)
    if d < size && outside src d from_ then Homes.remember saved d from_ else saved
  | .cmp .eq a b => if ok then equate saved a b else saved
  | .divmod q r (.lit n) (.lit d) =>
    if ok && q < size && r < size && q != r then
      Homes.remember (Homes.remember saved q (.lit (n / d))) r (.lit (n % d))
    else saved
  | _ => Homes.record size op saved

private theorem remembered (prior : Homes.Holds old s) (raw : runOp policy s m op = .ok out) (held : Homes.Holds saved out.slots) :
    Homes.Holds (remember s.size old op out.ok saved) out.slots := by
  unfold remember
  split
  · rename_i src d
    dsimp only
    split <;> try exact held
    rename_i input
    simp only [Bool.and_eq_true,decide_eq_true_eq] at input
    obtain ⟨v,at_,step⟩ := Result.bind_ok raw
    cases step
    apply Homes.remembered held
    have value := (Homes.original_value (a := .reg src) prior).trans at_
    rw [liveAt_set_self (by simpa [Array.set!_eq_setIfInBounds] using input.1)]
    cases where_ : Homes.original old (.reg src) with
    | lit w => simpa only [where_,Homes.meaning] using value.symm
    | reg i =>
      simp only [where_,outside,Bool.and_eq_true,bne_iff_ne] at input
      simpa only [where_,Homes.meaning,liveAt_set_other input.2.2,liveAt_set_other input.2.1] using value.symm
  · rename_i a b
    obtain ⟨u,x,h⟩ := Result.bind_ok raw
    obtain ⟨v,y,hit⟩ := Result.bind_ok h
    cases hit
    split <;> try exact held
    rename_i ok
    have eq : u = v := by simpa [Vive.Core.IR.Cmp.eval] using ok
    exact equated held ((meaning x).trans (eq ▸ (meaning y).symm))
  · rename_i q r n d
    simp only [runOp, readArg, pure, Except.pure, bind, Except.bind] at raw
    split at raw <;> cases raw
    · exact held
    · split <;> try exact held
      rename_i valid
      simp only [Bool.and_eq_true,decide_eq_true_eq,true_and,bne_iff_ne] at valid
      apply Homes.remembered
      · apply Homes.remembered held
        simp only [liveAt_set_other valid.2.symm,liveAt_set_self valid.1.1,Homes.meaning]
      · exact liveAt_set_self (by simpa [Array.set!_eq_setIfInBounds] using valid.1.2) _
  · exact Homes.recorded held raw

/-- Exclude an edge only when every possible transition has the other
outcome. Scheduled protocol actions can depart by either edge. -/
private def outcome (op : Op) : Option Bool :=
  match op with
  | .cmp fn a b => foldCmp fn a b
  | .protocol .. | .bank .. | .choice | .joinStart => none
  | _ => if op.canTakeFailure then none else some true

private theorem possible (raw : runOp policy s mem op = .ok out) (take : outcome op = some ok) : out.ok = ok := by
  unfold outcome at take
  split at take <;> try contradiction
  · obtain ⟨u,x,next⟩ := Result.bind_ok raw
    obtain ⟨v,y,hit⟩ := Result.bind_ok next
    cases hit
    exact compare x y take
  · split at take <;> try contradiction
    cases take
    exact (runOp_outcome raw).resolve_right (by assumption)

/-- Partial substitutions can add a register copy or an equality on
    the success edge. An unfolded binary operation adds neither. -/
private def addsBinding : Op → Op → Bool
  | .set d a, .set e b => d != e || a != b
  | .cmp .eq a b, .cmp .eq x y => a != x || b != y
  | .set .., _ | .cmp .eq .., _ => true
  | _, _ => false

/-- Remember the original register as well as a propagated literal.
At a loop join the equality of two registers can persist while the
literal inferred from the first incoming edge changes. -/
private def supplement (size : Nat) (facts : Homes.Facts) (more folded : Op) (ok : Bool) (saved : Homes.Facts) :=
  if addsBinding more folded then remember size facts more ok saved else saved

private theorem supplemented (valid : Homes.Holds facts s) (raw : runOp policy s m op = .ok out) (saved : Homes.Holds kept out.slots) :
    Homes.Holds (supplement s.size facts op folded out.ok kept) out.slots := by
  unfold supplement
  split
  · exact remembered valid raw saved
  · exact saved

private def second (size : Nat) (facts : Homes.Facts) (op folded : Op) (ok : Bool) (saved : Homes.Facts) :=
  match op with
  | .bin fn d a b =>
    let left := reduce (.bin fn d a (Homes.original facts b))
    let right := reduce (.bin fn d (Homes.original facts a) b)
    supplement size facts left folded ok (supplement size facts right folded ok saved)
  | .set .. | .cmp .. => supplement size facts op folded ok saved
  | _ => saved

private theorem second_kept (valid : Homes.Holds facts s) (raw : runOp policy s m op = .ok out) (saved : Homes.Holds kept out.slots) :
    Homes.Holds (second s.size facts op folded out.ok kept) out.slots := by
  have read a := (Homes.original_reads valid a).1
  unfold second
  split
  · rename_i fn d a b
    have left : runOp policy s m (.bin fn d a (Homes.original facts b)) = .ok out := by simpa only [runOp,read] using raw
    have right : runOp policy s m (.bin fn d (Homes.original facts a) b) = .ok out := by simpa only [runOp,read] using raw
    exact supplemented valid (reduce_raw left) (supplemented valid (reduce_raw right) saved)
  all_goals first | exact saved | exact supplemented valid raw saved

/-- A single row lets a store use a proved word and a later load
    refine word equalities. Each component retains its own meaning. -/
structure State where
  words : Homes.Facts
  fields : FieldWords.Facts
  cells : Cells.Facts

instance : DecidableEq State := fun a b =>
  decidable_of_iff (a.words == b.words && (a.fields == b.fields && a.cells == b.cells))
    (by cases a; cases b; simp)

instance : EmptyCollection State := ⟨⟨[],[],[]⟩⟩

structure Holds (state : State) (s : Slots) : Prop where
  words : Homes.Holds state.words s
  fields : FieldWords.Holds state.fields s
  cells : Cells.Holds state.cells s

private def meet (old out : State) : State :=
  ⟨Homes.intersect old.words out.words,
    Analysis.FactRules.join old.fields out.fields, Analysis.FactRules.join old.cells out.cells⟩

private theorem merged (same : meet old out == old) (valid : Holds out s) : Holds old s := by
  have eq := eq_of_beq same
  exact ⟨Homes.intersected (beq_iff_eq.mpr (congrArg State.words eq)) valid.words,
    Analysis.FactRules.joined (beq_iff_eq.mpr (congrArg State.fields eq)) valid.fields,
    Analysis.FactRules.joined (beq_iff_eq.mpr (congrArg State.cells eq)) valid.cells⟩

private def carry (live : Nat → Bool) (state : State) : State :=
  ⟨Homes.filter live state.words, FieldWords.keep live state.fields, Cells.keep live state.cells⟩

private theorem carried (prior : Holds state s) (test : ∀ i, live i = true → t[i]? = s[i]?) :
    Holds (carry live state) t :=
  ⟨Homes.kept prior.words test, FieldWords.kept prior.fields test, Cells.kept prior.cells test⟩

/-- A word read through a whole loan can use a saved access to its
    owner. A completed read establishes that the loan refers to an owner. -/
private def readBack (loans : Thunk Loans.Facts) (state : State) (op : Op) :=
  match op,state.cells with
  | .load dst i a,_::_ => match Loans.whole loans.get i with
    | some root => Cells.rewrite (Thunk.pure state.cells) (Thunk.pure state.words) (.load dst root a)
    | _ => op
  | _,_ => op

private theorem observed (places : Loans.Holds loans.get s) (known : Holds state s)
    (raw : runOp policy s m op = .ok out) : runOp policy s m (readBack loans state op) = .ok out := by
  unfold readBack
  split <;> try exact raw
  split <;> try exact raw
  rename_i root hit
  obtain ⟨v,via,base⟩ := Loans.backing places hit
  rw [Cells.matchesAccess (cells := Thunk.pure state.cells) (aliases := Thunk.pure state.words) known.cells known.words]
  obtain ⟨_,read,_⟩ := Result.bind_ok raw
  simp only [readWords,via] at read
  cases v <;> first | contradiction | simpa only [runOp,readWords,via,base,bind,Except.bind] using raw

private def fold (loans : Thunk Loans.Facts) (state : State) (op : Op) :=
  let projection := FieldWords.rewrite (Thunk.pure state.fields) loans op
  let direct := Loans.toCopy loans projection
  let forwarded := Cells.rewrite (Thunk.pure state.cells) (Thunk.pure state.words) direct
  reduce (substitute (Homes.original state.words) (readBack loans state forwarded))

/-- A folded load or arithmetic operation can write the same word back
    to its carrier. Equalities involving that carrier still hold. -/
private def selfCopy : Op → Bool
  | .set d (.reg src) => d == src
  | _ => false

private theorem selfCopy_slots (raw : runOp policy s m op = .ok out) (same : selfCopy op) :
    out.slots = s := by
  unfold selfCopy at same
  split at same <;> try contradiction
  rename_i dst src h
  cases eq_of_beq same
  obtain ⟨v,read,step⟩ := Result.bind_ok raw
  cases Except.ok.inj step
  obtain ⟨inside,value⟩ := Array.getElem?_eq_some_iff.mp (readArg_reg_iff.mp read)
  simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds,inside,←value]

private def update (eligible : Bool) (loans : Thunk Loans.Facts) (plan : Thunk CallFrame.Plan) (size : Nat)
    (state : State) (op folded : Op) (ok : Bool) : State :=
  if selfCopy folded then state else
    let saved := carry (survives plan op ok) state
    let words := remember size state.words folded ok (second size state.words op folded ok saved.words)
    ⟨words, FieldWords.refineWords eligible loans words saved.fields op ok,
      Cells.observe size state.words saved.cells op ok⟩

private def outgoing (eligible : Bool) (loans : Thunk Loans.Facts) (plan : Thunk CallFrame.Plan)
    (size : Nat) (facts : State) (op : Op) (y n : Nat) :=
  let folded := fold loans facts op
  Flow.branches y n (outcome folded) (update eligible loans plan size facts op folded)

def advance (eligible : Bool) (loans : Loans.Table) (plan : Thunk CallFrame.Plan) (code : Array Instr)
    (width pc : Nat) (facts : State) : List (Nat × State) :=
  match code[pc]? with
  | some (.jump j) => [(j,facts)]
  | some (.step op y n) => outgoing eligible (Loans.atPC loans pc) plan width facts op y n
  | _ => []

private theorem transition (places : Loans.Holds (Loans.atPC loans pc).get s) (valid : Flow.Valid Holds q facts s) (edge : CallFrame.SizedStep plan.get q policy pc s j t) :
    ∃ f, (j,f) ∈ advance eligible loans plan q.code q.decl.slotCount pc facts ∧ Flow.Valid Holds q f t := by
  have arity := edge.2.trans valid.1
  cases edge.1 with
  | jump site => exact ⟨facts,by simp [advance,site],valid⟩
  | @op _ m op out y n site raw =>
    let point := Loans.atPC loans pc
    let folded := fold point facts op
    have field := (FieldWords.rewritten (fields := Thunk.pure facts.fields) valid.2.fields places).trans raw
    have direct := (Loans.toCopy_eq places).trans field
    have forwarded := (Cells.matchesAccess (cells := Thunk.pure facts.cells) (aliases := Thunk.pure facts.words)
      valid.2.cells valid.2.words).trans direct
    have reduced := reduce_raw ((substituted valid.2.words).trans (observed places valid.2 forwarded))
    have next : Holds (update eligible point plan s.size facts op folded out.ok) out.slots := by
      unfold update
      split
      · rw [selfCopy_slots reduced (by assumption)]
        exact valid.2
      · have saved := carried valid.2 (fun _ survived => keeps (plan := plan) raw survived)
        have words := remembered valid.2.words reduced (second_kept (folded := folded) valid.2.words raw saved.words)
        exact ⟨words,FieldWords.refined places raw words saved.fields,Cells.observed raw valid.2.words saved.cells⟩
    refine ⟨_,?_,arity,next⟩
    simp only [advance,site,outgoing,←Proc.slots_length,←valid.1,point,folded]
    exact Flow.mem_branches fun _ h => possible reduced h
  | @denied op _ _ y site may =>
    refine ⟨carry (survives plan op false) facts,?_,arity,carried valid.2 (fun _ _ => rfl)⟩
    simp only [advance,site]
    cases may <;> exact List.mem_cons_of_mem _ List.mem_cons_self
  | @scheduled op _ ok _ y n site obs =>
    refine ⟨_,?_,arity,carried valid.2 (fun _ survived => scheduled (plan := plan) obs survived)⟩
    simp only [advance,site]
    cases obs <;> first
      | exact List.mem_cons_self
      | exact List.mem_cons_of_mem _ List.mem_cons_self
      | cases ok <;> first | exact List.mem_cons_self | exact List.mem_cons_of_mem _ List.mem_cons_self
  | @call name ts args ws _ _ y n site ok same =>
    refine ⟨carry (survives plan (.call name ts args ws) ok) facts,?_,arity,carried valid.2 same⟩
    simp only [advance,site]
    cases ok
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_self

def infer (plan : Thunk CallFrame.Plan) (q : CheckedProc) (seed : Homes.Facts := [])
    (loans : Loans.Table := Loans.table plan q) :=
  let eligible := q.decl.args.any Slot.sharedReferenceInput
  Analysis.forward q.code.size ⟨seed,[],[]⟩ meet (advance eligible loans plan q.code q.decl.slotCount)

def stateAt (plan : Thunk CallFrame.Plan) (q : CheckedProc) (seed : Homes.Facts) (pc : Nat) :=
  Flow.row (infer plan q seed) pc

def aliases (plan : Thunk CallFrame.Plan) (q : CheckedProc) (seed : Homes.Facts) (pc : Nat) :=
  (stateAt plan q seed pc).words

private theorem seeded (initial : Homes.Holds seed s) : Holds ⟨seed,[],[]⟩ s :=
  ⟨initial,by simp [FieldWords.Holds],by simp [Cells.Holds,Flow.Holds]⟩

theorem onVisitState (path : Analysis.Visit (CallFrame.SizedStep plan.get q policy) start pc slots)
    (arity : start.size = q.decl.slots.length) (initial : Homes.Holds seed start) :
    Flow.mayVisit (infer plan q seed) pc ∧ Holds (stateAt plan q seed pc) slots :=
  Flow.onVisit (fun _ => seeded (seed := []) (by simp [Homes.Holds])) merged
    (fun prior valid step => transition (Loans.onVisit prior arity) valid step)
    path arity (seeded initial)

theorem onVisit (path : Analysis.Visit (CallFrame.SizedStep plan.get q policy) start pc slots)
    (arity : start.size = q.decl.slots.length) (initial : Homes.Holds seed start) :
    Homes.Holds (aliases plan q seed pc) slots :=
  (onVisitState path arity initial).2.words

end Vive.Compiler.Optimization.WordFlow
