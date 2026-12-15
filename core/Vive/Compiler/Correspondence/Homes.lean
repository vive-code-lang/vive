-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Flow
import Vive.Core.DeferredIndex
import Vive.Core.IR.Arg
import Vive.Core.ReferenceFacts
import Vive.Core.RangeReference
import Vive.Core.Reference.Provider.History
import Vive.Compiler.Correspondence.Equality
import Vive.Compiler.Correspondence.Reads
import Vive.Core.Reference.Preparation
import Vive.Core.Reference.Refusal

/-! A scalar copy can have several storage homes. Recover equality from
    executed copies and their write footprints, independently of SSA names. -/
namespace Vive.Compiler.Correspondence.Frame.Homes
open Core Reference

abbrev Facts := List (Nat × Arg)

def meaning (s : Slots) : Arg → Result Value
  | .lit w => .ok (.word w)
  | .reg i => liveAt s i

def Holds (facts : Facts) (s : Slots) :=
  ∀ eq ∈ facts, liveAt s eq.1 = meaning s eq.2

def stable (op : Op) (i : Nat) : Bool :=
  match op with
  | .joinStart | .boolEq .. => true
  | .host h => h.destination != some i
  | .borrowCell d .. | .borrow d .. | .init d .. | .sinit d .. | .openSlice d .. | .capacity d .. => d != i
  | .cellNew d x | .cellTake x d
  | .compactNext x d | .compactNextBack x d | .compactKeep x d | .compactClose d x => d != i && x != i
  | _ => Range.preservesSlot i op

private theorem untouched {s : Slots} {step : Result Effect} {i : Nat} (raw : step = .ok out)
    (ok : Result.Ensures (fun t : Effect => t.slots[i]? = s[i]?) step) : out.slots[i]? = s[i]? := by
  unfold Result.Ensures at ok
  exact ok _ raw

theorem sameSlot (raw : runOp policy s m op = .ok out)
    (safe : stable op i = true) : out.slots[i]? = s[i]? := by
  unfold stable at safe
  split at safe
  · cases raw; rfl
  · obtain ⟨_,_,next⟩ := Result.bind_ok raw
    obtain ⟨_,_,finish⟩ := Result.bind_ok next
    cases finish; rfl
  · rcases (host_frame raw).2 with h|⟨d,v,dest,h⟩
    · rw [h]
    · have ne : d ≠ i := by simpa [dest] using safe
      simp [h,Array.set!_eq_setIfInBounds,ne]
  all_goals try exact Range.preservesSlot_sound raw safe
  all_goals
    apply untouched raw
    simp only [Bool.and_eq_true,bne_iff_ne] at safe
    simp only [runOp,projectWindow]
    repeat' first
      | intro _
      | simp (disch := omega) only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw,
          Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne]
      | split

def filter (ok : Nat → Bool) (facts : Facts) : Facts :=
  let live := fun (p : Nat × Arg) => ok p.1 && IR.Arg.onRegister ok p.2
  if facts.all live then facts else facts.filter live

theorem retained (hit : p ∈ filter ok facts) : p ∈ facts ∧ ok p.1 ∧ IR.Arg.onRegister ok p.2 := by
  unfold filter at hit
  dsimp only at hit
  split at hit
  · rename_i all
    exact ⟨hit, Bool.and_eq_true_iff.mp (List.all_eq_true.mp all p hit)⟩
  · exact (List.mem_filter.mp hit).imp_right Bool.and_eq_true_iff.mp

private abbrev keep (op : Op) := filter (stable op)

theorem kept (valid : Holds facts s) (same : ∀ i, ok i = true → t[i]? = s[i]?) : Holds (filter ok facts) t := by
  rintro ⟨i,r⟩ mem
  obtain ⟨had,left,right⟩ := retained mem
  have prior := valid _ had
  cases r with
  | lit w => simpa only [meaning,liveAt,same _ left] using prior
  | reg j => simpa only [meaning,liveAt,same _ left,same _ right] using prior

/-- Keep a second equality when copies of the same register outlive
    their source, or when two bindings receive the same constant.
    Prefer the observed binding so a sibling cannot hide a literal. -/
def remember (saved : Facts) (dst : Nat) (src : Arg) : Facts :=
  (dst,src) :: match saved.find? (fun p => p.2 == src) with
    | none => saved
    | some pair => (dst,.reg pair.1)::saved

theorem remembered (valid : Holds saved s) (written : liveAt s dst = meaning s src) :
    Holds (remember saved dst src) s := by
  unfold remember
  refine List.forall_mem_cons.mpr ⟨written,?_⟩
  split
  · exact valid
  · next pair eq =>
    have sibling := valid pair (List.mem_of_find?_eq_some eq)
    have same : pair.2 = src := by simpa using List.find?_some eq
    rw [same] at sibling
    exact List.forall_mem_cons.mpr ⟨written.trans sibling.symm,valid⟩

def record (size : Nat) (op : Op) (saved : Facts) : Facts :=
  match op with
  | .set dst (.lit w) => if dst < size then remember saved dst (.lit w) else saved
  | .scalar dst (.boolSet b) => if dst < size then remember saved dst (.lit (if b then 1 else 0)) else saved
  | .set dst (.reg src) | .scalar dst (.copy src) =>
    if dst < size && dst != src then remember saved dst (.reg src) else saved
  | _ => saved

private def relocate (src dst i : Nat) := if i = src then dst else i

private def relocateArg (src dst : Nat) : Arg → Arg
  | .lit w => .lit w
  | .reg i => .reg (relocate src dst i)

/-- A move vacates its source. Equalities about that value now refer to
    its destination. Equalities about the old destination expire. -/
private def moved (src dst : Nat) (facts : Facts) : Facts :=
  facts.filterMap fun pair =>
    if pair.1 = dst ∨ pair.2 = .reg dst then none
    else some (relocate src dst pair.1, relocateArg src dst pair.2)

private theorem movedAt (raw : runOp policy s m (.move src dst) = .ok out)
    (bound : dst < s.size) (away : i ≠ dst) :
    liveAt out.slots (relocate src dst i) = liveAt s i := by
  obtain ⟨v,read,step⟩ := Result.bind_ok raw
  cases step
  unfold relocate
  split
  · subst i
    rw [liveAt_set_self (by simpa using bound), read]
  · rename_i distinct
    rw [liveAt_set_other away.symm, liveAt_set_other (Ne.symm distinct)]

private theorem movedHolds (valid : Holds facts s)
    (raw : runOp policy s m (.move src dst) = .ok out) (bound : dst < s.size) :
    Holds (moved src dst facts) out.slots := by
  intro pair hit
  obtain ⟨⟨i,a⟩,had,found⟩ := List.mem_filterMap.mp hit
  dsimp at found
  split at found
  · cases found
  · next fresh =>
    cases found
    obtain ⟨left,right⟩ := not_or.mp fresh
    have eq := valid _ had
    change liveAt out.slots (relocate src dst i) = meaning out.slots (relocateArg src dst a)
    rw [movedAt raw bound left]
    cases a with
    | lit _ => exact eq
    | reg j =>
      have ne : j ≠ dst := by simpa using right
      simpa only [meaning,relocateArg,movedAt raw bound ne] using eq

def update (size : Nat) (op : Op) (facts : Facts) :=
  match op with
  | .move src dst => if dst < size then moved src dst facts else keep op facts
  | _ => record size op (keep op facts)

private theorem copied {s : Slots} (bound : dst < s.size) (ne : dst ≠ src)
    (read : liveAt s src = .ok v) :
    liveAt (s.set! dst (some v)) dst = liveAt (s.set! dst (some v)) src := by
  rw [liveAt_set_self bound,liveAt_set_other ne,read]

theorem recorded (ok : Holds saved out.slots) (raw : runOp policy s m op = .ok out) :
    Holds (record s.size op saved) out.slots := by
  unfold record
  split <;> try exact ok
  all_goals split <;> try exact ok
  all_goals try
    rename_i inRange
    cases raw
    exact remembered ok (liveAt_set_self inRange _)
  all_goals
    rename_i valid
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at valid
    apply remembered ok
    obtain ⟨value,read,step⟩ := Result.bind_ok raw
    obtain ⟨v,src,result⟩ := Result.bind_ok read
  · cases v <;> simp [throw,pure,Except.pure] at result
    cases result
    cases step
    exact copied valid.1 valid.2 src
  · cases result
    cases step
    exact copied valid.1 valid.2 src

theorem evolved (ready : Holds facts s) (raw : runOp policy s m op = .ok out) :
    Holds (update s.size op facts) out.slots := by
  have preserved := kept ready (fun _ survives => sameSlot raw survives)
  unfold update
  split
  · split
    · exact movedHolds ready raw (by assumption)
    · exact preserved
  · exact recorded preserved raw

/-- Follow surviving copy facts from newest to oldest. A move has
    already relocated its value. Register-only reads skip literals. -/
def original (facts : Facts) (a : Arg) (literals := true) : Arg :=
  match facts, a with
  | [],a => a
  | _::_,a@(.lit _) => a
  | (dst,src)::rest,a@(.reg i) =>
    original rest (if i = dst ∧ usable src literals then src else a) literals
where
  usable (arg : Arg) (allow : Bool) := allow || (arg matches .reg _)

theorem original_value (held : Holds facts s) (literals := true) :
    meaning s (original facts a literals) = meaning s a := by
  induction facts generalizing a with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨dst,src⟩
    obtain ⟨copy,prior⟩ := List.forall_mem_cons.mp held
    cases a with
    | lit _ => rfl
    | reg i =>
      rw [original,ih prior]
      split
      · rename_i hit
        cases hit.1
        exact copy.symm
      · rfl

private def entails (facts : Facts) (eq : Nat × Arg) :=
  original facts (.reg eq.1) == original facts eq.2

private theorem entailed (held : Holds facts s) (h : entails facts eq = true) :
    liveAt s eq.1 = meaning s eq.2 :=
  (original_value (a := .reg eq.1) held).symm.trans
    ((congrArg (meaning s) (eq_of_beq h)).trans (original_value held))

/-- Keep an old equality when the incoming edge carries it directly or
derives it by following a chain of copies. At a loop header, removing a
different equality cannot invalidate either justification. -/
def intersect (a b : Facts) := a.filter fun pair => b.contains pair || entails b pair

theorem intersected (eq : intersect old out == old) (h : Holds out s) : Holds old s := by
  rw [←beq_iff_eq.mp eq]
  intro pair mem
  rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp mem).2 with literal|derived
  · exact h pair (List.contains_iff_mem.mp literal)
  · exact entailed h derived

/-- An equality may reach a loop header by two initializations on entry
    and an explicit copy on the backedge. Retain facts entailed on both. -/
private def both (a b : Facts) :=
  if a == b then b else
  a.filter (entails b) ++ b.filter (fun eq => !a.contains eq && entails a eq)

private theorem joined (equal : both old out == old) (fits : Holds out s) : Holds old s := by
  rw [←beq_iff_eq.mp equal]
  unfold both
  split
  · exact fits
  · intro eq h
    rcases List.mem_append.mp h with left|right
    · exact entailed fits (List.mem_filter.mp left).2
    · exact fits eq (List.mem_filter.mp right).1

private def isCall (op : Op) := op matches .call ..

/-- Ordinary refusal preserves the incoming slots. A call can restore
    changed arguments on either exit. -/
private def transfer (q : CheckedProc) (pc : Nat) (facts : Facts) : List (Nat × Facts) :=
  match q.code[pc]? with
  | some (.jump k) => [(k,facts)]
  | some (.step op y n) =>
    let updated := update q.decl.slots.length op facts
    if y = n then [(y,updated)]
    else [(y,updated),(n,if isCall op then updated else facts)]
  | _ => []

private def Valid (q : CheckedProc) (facts : Facts) (s : Slots) :=
  s.size = q.decl.slots.length ∧ Holds facts s

theorem sameScheduled (step : Provider.Observed dec op s ok t)
    (same : stable op i) : t[i]? = s[i]? := by
  cases step <;> first | rfl | cases same

private theorem arrival (hit : q.code[pc]? = some (.step op y n)) (old : Valid q facts s)
    (next : Valid q (update q.decl.slots.length op facts) t)
    (refused : ok = false → isCall op = false → t = s) :
    ∃ f, ((if ok then y else n),f) ∈ transfer q pc facts ∧ Valid q f t := by
  simp only [transfer,hit]
  by_cases same : y = n
  · subst n; exact ⟨_,by simp,next⟩
  cases ok
  · cases call : isCall op
    · exact ⟨facts,by simp [same,call],(refused rfl call) ▸ old⟩
    · exact ⟨_,by simp [same,call], next⟩
  · exact ⟨_,by simp [same],next⟩

private theorem transition (valid : Valid q facts s) (step : RawStep q policy pc s j t) :
    ∃ f, (j,f) ∈ transfer q pc facts ∧ Valid q f t := by
  cases step with
  | jump h => exact ⟨facts, by simp [transfer,h],valid⟩
  | op h ran =>
    refine arrival h valid ?_ (fun no _ => runOp_refused ran no)
    rw [←valid.1]
    exact ⟨(run_size ran).trans valid.1,evolved valid.2 ran⟩
  | denied hit allowed =>
    rename_i op y
    have same : update q.decl.slots.length op facts = keep op facts := by cases allowed <;> rfl
    refine arrival (ok := false) hit valid ?_ (fun _ _ => rfl)
    rw [same]
    exact ⟨valid.1,kept valid.2 (fun _ _ => rfl)⟩
  | @scheduled op y n ok out hit event =>
    have same : update q.decl.slots.length op facts = keep op facts := by cases event <;> rfl
    refine arrival hit valid ?_ ?_
    · rw [same]; exact ⟨event.size.trans valid.1,kept valid.2 (fun _ held => sameScheduled event held)⟩
    · intro no _; cases event <;> first | contradiction | rfl
  | windowRefused h =>
    exact arrival (ok := false) h valid ⟨valid.1,kept valid.2 (fun _ _ => rfl)⟩ (fun _ _ => rfl)
  | call h answer out =>
    rename_i yes no args name types windows
    refine arrival h valid ⟨?_,kept valid.2 ?_⟩ (by simp [isCall])
    · simpa only [restoreArgs_size,moveArgs_size] using valid.1
    · intro i survives
      exact Range.call_other _ _ _ _ (by simpa [stable] using survives)

def infer (q : CheckedProc) := Analysis.forward q.code.size [] both (transfer q)

def known (q : CheckedProc) : Nat → Facts :=
  let result := infer q
  fun pc => (result.bind fun table => table[pc]?.join).getD []

/-- Keep one alias table per worker. Each site still receives precisely
    the facts justified by the unprepared reader. -/
abbrev Reader (q : CheckedProc) := {get : Nat → Facts // get = known q}

def reader (q : CheckedProc) : Reader q :=
  let table := deferredIndex fun _ => infer q
  ⟨fun pc => (table.get.bind fun rows => rows[pc]?.join).getD [],rfl⟩

theorem knowledge (arity : start.size = q.decl.slots.length)
    (reach : Analysis.Visit (RawStep q policy) start pc slots) :
    Holds (known q pc) slots := by
  unfold known
  cases result : infer q with
  | none => simp [Holds]
  | some table =>
    obtain ⟨fs,hit,_,valid⟩ := Analysis.closed_facts_on_visit (meaning := Valid q)
      (Analysis.forward_closed result) ⟨arity,by simp [Holds]⟩ (fun ok hold => ⟨hold.1, joined ok hold.2⟩)
      (fun valid step => transition valid step) reach
    change table[pc]?.join = some fs at hit
    change Holds (table[pc]?.join.getD []) slots
    rw [hit]
    exact valid

def register (facts : Facts) (i : Nat) :=
  match original facts (.reg i) false with
  | .reg j => j
  | .lit _ => i

theorem original_register (held : Holds facts s) :
    liveAt s (register facts i) = liveAt s i := by
  unfold register
  split
  · rename_i j hit
    simpa only [hit,meaning] using original_value (a := .reg i) held false
  · rfl

private theorem equal_reads (same : meaning s a = meaning s b) :
    readArg s a = readArg s b ∧ readInteger s a = readInteger s b := by
  cases a <;> cases b <;> simp only [meaning] at same
  case lit.lit => cases same; exact ⟨rfl,rfl⟩
  case lit.reg => simp [readArg,readInteger,←same,bind,Except.bind,pure,Except.pure]
  case reg.lit => simp [readArg,readInteger,same,bind,Except.bind,pure,Except.pure]
  case reg.reg => simp only [readArg,readInteger,same,and_self]

theorem original_reads (held : Holds facts s) (a : Arg) :
    readArg s (original facts a) = readArg s a ∧ readInteger s (original facts a) = readInteger s a :=
  equal_reads (original_value held)

def sameWord (facts : Facts) (a b : Arg) :=
  a == b || original facts a == original facts b

theorem same_value (h : sameWord facts a b) (holds : Holds facts s) :
    meaning s a = meaning s b := by
  rcases Bool.or_eq_true_iff.mp h with eq|agrees
  · rw [eq_of_beq eq]
  · exact (original_value holds).symm.trans
      ((congrArg (meaning s) (eq_of_beq agrees)).trans (original_value holds))

theorem same_read (h : sameWord facts a b) (holds : Holds facts s) :
    readArg s a = readArg s b := (equal_reads (same_value h holds)).1

private def normalized (facts : Facts) (op : Op) :=
  mapScalars (register facts) (mapReads (original facts) op)

private def matchesReads (facts : Facts) (a b : Op) :=
  if a = b then true
  else !(b matches .bank .. | .protocol .. | .choice | .joinStart | .call ..) &&
    decide (normalized facts a = normalized facts b)

private theorem read_match (h : matchesReads facts a b = true) :
    normalized facts a = normalized facts b := by
  unfold matchesReads at h
  split at h
  · rename_i e; rw [e]
  · exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

def windows (facts : Facts) : List CallWindow → List CallWindow → Bool
  | [],[] => true
  | w::ws,v::vs => w.position == v.position && w.stride == v.stride && sameWord facts w.start v.start &&
      sameWord facts w.count v.count && windows facts ws vs
  | _,_ => false

theorem window_inputs (held : Holds facts s) (h : windows facts a b = true) :
    a.map (windowRead s) = b.map (windowRead s) := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [windows]
  | cons w ws ih =>
    cases b with
    | nil => cases h
    | cons v vs =>
      simp only [windows,Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨⟨⟨⟨pos,width⟩,start⟩,count⟩,rest⟩ := h
      simp only [List.map_cons,windowRead,pos,width,same_read start held,same_read count held,ih rest]

private def inputs (facts : Facts) : List Arg → List Arg → Bool
  | [],[] => true
  | x::xs,y::ys => sameWord facts x y && inputs facts xs ys
  | _,_ => false

private theorem equal_inputs (held : Holds facts s) (h : inputs facts a b = true) :
    a.map (readArg s) = b.map (readArg s) ∧ a.mapM (readArg s) = b.mapM (readArg s) := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [inputs]
  | cons x xs ih =>
    cases b with
    | nil => cases h
    | cons y ys =>
      obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨vals,read⟩ := ih rest
      simp only [List.map_cons,List.mapM_cons,same_read one held,vals,read,and_self]

def matchesOp (facts : Facts) (a b : Op) : Bool :=
  match a,b with
  | .call n ts args ws,.call m us given vs =>
    n == m && decide (ts = us) && args == given && windows facts ws vs
  | .fromWords d xs,.fromWords e ys => d == e && inputs facts xs ys
  | _,_ => matchesReads facts a b

private theorem inputs_self (xs : List Arg) : inputs facts xs xs := by
  induction xs <;> simp [inputs,sameWord, *]

private theorem windows_self (xs : List CallWindow) : windows facts xs xs := by
  induction xs <;> simp [windows,sameWord, *]

private theorem matches_self (op : Op) : matchesOp facts op op := by
  unfold matchesOp
  split <;> simp_all [windows_self,inputs_self,matchesReads]

/-- Equal operations require no redirection. Delay the whole-worker flow
    analysis until the first different pair of operands. -/
def Reader.matches (homes : Reader q) (pc : Nat) (a b : Op) : Bool :=
  decide (a = b) || matchesOp (homes.val pc) a b

theorem Reader.matches_eq (homes : Reader q) (pc : Nat) (a b : Op) :
    homes.matches pc a b = matchesOp (known q pc) a b := by
  unfold Reader.matches
  rw [homes.property]
  by_cases same : a = b <;> simp [same,matches_self]

/-- Scalar redirection can affect the subscript, while its
    enclosing descriptor and field path are retained. -/
theorem projection {op : Op} (h : matchesOp facts (.object (.project dst src idx pr)) op = true) :
    ∃ arg, op = .object (.project dst src arg pr) ∧ sameWord facts idx arg := by
  have eq := read_match (a:=.object (.project dst src idx pr)) (b:=op) h
  cases op <;> try contradiction
  case host op | destination op => cases op <;> contradiction
  case object value =>
    cases value <;> try contradiction
    rename_i out from_ i fmt
    change Operation.object (ObjectOp.project dst src (original facts idx) pr) =
      Operation.object (ObjectOp.project out from_ (original facts i) fmt) at eq
    obtain ⟨rfl,rfl,same,rfl⟩ := ObjectOp.project.inj (Operation.object.inj eq)
    exact ⟨i,rfl,by simp [sameWord,same]⟩

theorem objectRead {op : Op} (h : matchesOp facts (.object (.read dst src idx pr)) op = true) :
    ∃ arg, op = .object (.read dst src arg pr) ∧ sameWord facts idx arg := by
  have eq := read_match (a:=.object (.read dst src idx pr)) (b:=op) h
  cases op <;> try contradiction
  case host op | destination op => cases op <;> contradiction
  case object value =>
    cases value <;> try contradiction
    rename_i out from_ i fmt
    change Operation.object (ObjectOp.read dst src (original facts idx) pr) =
      Operation.object (ObjectOp.read out from_ (original facts i) fmt) at eq
    obtain ⟨rfl,rfl,same,rfl⟩ := ObjectOp.read.inj (Operation.object.inj eq)
    exact ⟨i,rfl,by simp [sameWord,same]⟩

theorem same_effect (h : matchesOp facts a b = true) (holds : Holds facts s)
    (ran : runOp policy s m b = .ok out) : runOp policy s m a = .ok out := by
  unfold matchesOp at h
  split at h
  · simp [runOp,throw] at ran
  · simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨rfl,read⟩ := h
    obtain ⟨args,equal⟩ := equal_inputs holds read
    have len := congrArg List.length args
    simp only [List.length_map] at len
    simpa only [runOp,len,List.mapM_toArray,equal] using ran
  · have unchanged (op : Op) :
        (runOp policy s m (normalized facts op)).toOption = (runOp policy s m op).toOption := by
      rw [normalized, run_mapScalars (fun _ => original_register holds),
        run_mapReads (fun _ => (equal_reads (original_value holds)).1) (fun _ => (equal_reads (original_value holds)).2)]
    have hit : (runOp policy s m a).toOption = some out := by
      rw [←unchanged a,read_match h,unchanged b,ran]; rfl
    cases seen : runOp policy s m a <;> simp_all [Except.toOption]

/-- Observation records the selected worker, type arguments, actual slot
    positions and values of each projected window. -/
theorem same_call (h : matchesOp facts a (.call n ts args ws) = true) (held : Holds facts s) :
    ∃ us, a = .call n ts args us ∧ us.map (windowRead s) = ws.map (windowRead s) ∧
      prepareCall s args us = prepareCall s args ws := by
  unfold matchesOp at h
  split at h
  · rename_i eq
    cases eq
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,bounds⟩ := h
    have eq := window_inputs held bounds
    exact ⟨_,rfl,eq,prepare_congr _ _ eq⟩
  · contradiction
  · simp [matchesReads] at h
    exact ⟨ws,h,rfl,rfl⟩

theorem same_request (h : matchesOp facts a b = true) (held : Holds facts s)
    (eligible : Provider.canRefuse b = true) :
    Provider.canRefuse a = true ∧ request s a = request s b := by
  unfold matchesOp at h
  split at h <;> try contradiction
  · simp only [Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨rfl,by simp only [request,h.1,(equal_inputs held h.2).1]⟩
  · have unchanged (op : Op) : denial s (normalized facts op) = denial s op := by
      rw [normalized,scalar_denial,same_denial (fun _ => (equal_reads (original_value held)).1)]
    have both : denial s a = denial s b := by rw [←unchanged a,read_match h,unchanged b]
    simp only [denial,eligible,↓reduceIte] at both
    split at both
    · exact ⟨by assumption,Option.some.inj both⟩
    · contradiction

theorem same_scheduled (h : matchesOp facts a b = true) (event : Provider.Observed dec b s ok t) : a = b := by
  cases event <;> simpa [matchesOp,matchesReads] using h

end Vive.Compiler.Correspondence.Frame.Homes
