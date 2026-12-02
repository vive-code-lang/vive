-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.RangeReference
import Vive.Core.Reference.Provider.History
import Vive.Compiler.Correspondence.Equality

/-! A scalar copy can have several storage homes. Recover equality from
    executed copies and their write footprints, independently of SSA names. -/
namespace Vive.Compiler.Correspondence.Frame.Homes
open Core Reference

abbrev Facts := List (Nat × Nat)

def Holds (facts : Facts) (s : Slots) :=
  ∀ eq ∈ facts, liveAt s eq.1 = liveAt s eq.2

def stable (op : Op) (i : Nat) : Bool :=
  match op with
  | .joinStart => true
  | .borrowCell d .. | .borrow d .. | .init d .. => d != i
  | _ => Range.preservesSlot i op

theorem sameSlot (raw : runOp policy s m op = .ok out)
    (safe : stable op i = true) : out.slots[i]? = s[i]? := by
  unfold stable at safe
  split at safe
  · cases raw; rfl
  · obtain ⟨_,_,next⟩ := Result.bind_ok raw
    obtain ⟨_,_,finish⟩ := Result.bind_ok next
    dsimp only at finish
    split at finish <;> try contradiction
    all_goals
      simp only [bind,Except.bind,pure,Except.pure] at finish
      split at finish <;> cases finish <;> simp [Array.set!_eq_setIfInBounds,bne_iff_ne.mp safe]
  · obtain ⟨_,_,eq⟩ := Result.bind_ok raw
    cases eq
    simp [Array.set!_eq_setIfInBounds,bne_iff_ne.mp safe]
  · obtain ⟨_,_,eq⟩ := Result.bind_ok raw
    dsimp only at eq
    split at eq <;> cases eq <;> simp [Array.set!_eq_setIfInBounds,bne_iff_ne.mp safe]
  · obtain ⟨changed,writes,away⟩ := Range.preservesSlot_on_edge safe out.ok
    exact Range.reference_writes raw writes i away

private def keep (op : Op) (facts : Facts) : Facts :=
  facts.filter fun pair => stable op pair.1 && stable op pair.2

private theorem kept (valid : Holds facts s)
    (same : ∀ i, stable op i = true → t[i]? = s[i]?) : Holds (keep op facts) t := by
  intro eq mem
  obtain ⟨had,both⟩ := List.mem_filter.mp mem
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp both
  simpa only [liveAt,same _ left,same _ right] using valid _ had

private def update (size : Nat) (op : Op) (facts : Facts) :=
  let saved := keep op facts
  match op with
  | .set dst (.reg src) | .scalar dst (.copy src) =>
    if dst < size && dst != src then (dst,src)::saved else saved
  | _ => saved

private theorem copied {s : Slots} (bound : dst < s.size) (ne : dst ≠ src)
    (read : liveAt s src = .ok v) :
    liveAt (s.set! dst (some v)) dst = liveAt (s.set! dst (some v)) src := by
  rw [liveAt_set_self bound,liveAt_set_other ne,read]

private theorem evolved (ready : Holds facts s) (raw : runOp policy s m op = .ok out) :
    Holds (update s.size op facts) out.slots := by
  have ok : Holds (keep op facts) out.slots := kept ready (fun _ survives => sameSlot raw survives)
  unfold update
  split <;> try exact ok
  all_goals split <;> try exact ok
  all_goals
    rename_i valid
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at valid
    refine List.forall_mem_cons.mpr ⟨?_,ok⟩
    obtain ⟨value,read,step⟩ := Result.bind_ok raw
    obtain ⟨v,src,result⟩ := Result.bind_ok read
  · cases v <;> simp [throw,pure,Except.pure] at result
    cases result
    cases step
    exact copied valid.1 valid.2 src
  · cases result
    cases step
    exact copied valid.1 valid.2 src

private def both (a b : Facts) := a.filter b.contains

private def transfer (q : CheckedProc) (pc : Nat) (facts : Facts) : List (Nat × Facts) :=
  match q.code[pc]? with
  | some (.jump k) => [(k,facts)]
  | some (.step op y n) =>
    let updated := update q.decl.slots.length op facts
    [(y,updated),(n,updated)]
  | _ => []

private def Valid (q : CheckedProc) (facts : Facts) (s : Slots) :=
  s.size = q.decl.slots.length ∧ Holds facts s

private theorem transition (valid : Valid q facts s) (step : RawStep q policy pc s j t) :
    ∃ f, (j,f) ∈ transfer q pc facts ∧ Valid q f t := by
  cases step with
  | jump h => exact ⟨facts, by simp [transfer,h],valid⟩
  | op h ran =>
    exact ⟨_,by simp only [transfer,h,←valid.1]; split <;> simp, (run_size ran).trans valid.1,evolved valid.2 ran⟩
  | windowRefused h =>
    rename_i name types args w ws yes
    exact ⟨keep (.call name types args (w::ws)) facts,by simp [transfer,h,update],valid.1,kept valid.2 (fun _ _ => rfl)⟩
  | call h answer out =>
    rename_i yes no args name types windows
    refine ⟨keep (.call name types args windows) facts,by cases answer <;> simp [transfer,h,update],?_,kept valid.2 ?_⟩
    · simpa only [restoreArgs_size,moveArgs_size] using valid.1
    · intro i survives
      exact Range.call_other _ _ _ _ (by simpa [stable] using survives)

def infer (q : CheckedProc) := Analysis.forward q.code.size [] both (transfer q)

def known (q : CheckedProc) : Nat → Facts :=
  let result := infer q
  fun pc => (result.bind fun table => table[pc]?.join).getD []

theorem denial (eligible : Provider.canRefuse op = true) :
    Provider.allocation op = true ∨ op = .joinStart := by
  rcases Bool.or_eq_true_iff.mp eligible with requested | joined
  · exact .inl requested
  · right
    split at joined <;> first | rfl | contradiction

inductive Edge (q : CheckedProc) (policy : RunPolicy) : Nat → Slots → Nat → Slots → Prop where
  | raw (edge : RawStep q policy pc s j t) : Edge q policy pc s j t
  | denied (hit : q.code[pc]? = some (.step op y n)) (eligible : Provider.canRefuse op = true) :
      Edge q policy pc s n s

private theorem visitStep (valid : Valid q facts s) (step : Edge q policy pc s j t) :
    ∃ f, (j,f) ∈ transfer q pc facts ∧ Valid q f t := by
  cases step with
  | raw e => exact transition valid e
  | denied hit eligible =>
    rename_i op y
    have same : update q.decl.slots.length op facts = keep op facts := by
      rcases denial eligible with allocation | rfl
      · unfold Provider.allocation at allocation
        split at allocation <;> first | contradiction | rfl
      · rfl
    exact ⟨keep op facts,by simp [transfer,hit,same],valid.1,kept valid.2 (fun _ _ => rfl)⟩

theorem established (arity : start.size = q.decl.slots.length)
    (reach : Analysis.Visit (Edge q policy) start pc slots) :
    Holds (known q pc) slots := by
  unfold known
  cases result : infer q with
  | none => simp [Holds]
  | some table =>
    have merge {old out : Facts} {s : Slots} (equal : both old out == old)
        (fits : Valid q out s) : Valid q old s := by
      rw [←beq_iff_eq.mp equal]
      exact ⟨fits.1,fun eq h => fits.2 eq (List.contains_iff_mem.mp (List.mem_filter.mp h).2)⟩
    obtain ⟨fs,hit,_,valid⟩ := Analysis.closed_facts_on_visit (meaning := Valid q)
      (Analysis.forward_closed result) ⟨arity,by simp [Holds]⟩ (fun ok hold => merge ok hold)
      (fun valid step => visitStep valid step) reach
    change table[pc]?.join = some fs at hit
    change Holds (table[pc]?.join.getD []) slots
    rw [hit]
    exact valid

theorem knowledge (arity : start.size = q.decl.slots.length)
    (reach : Analysis.Visit (RawStep q policy) start pc slots) :
    Holds (known q pc) slots := by
  apply established (policy := policy) arity
  induction reach with
  | entry => exact .entry
  | next _ edge prior => exact .next prior (.raw edge)

def alias (facts : Facts) (a b : Nat) := a == b || facts.contains (a,b) || facts.contains (b,a)

theorem same_value (h : alias facts a b = true) (holds : Holds facts slots) :
    liveAt slots a = liveAt slots b := by
  simp only [alias,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at h
  rcases h with (rfl|left)|right
  · rfl
  · exact holds _ left
  · exact (holds _ right).symm

def sameWord (facts : Facts) (x y : Arg) :=
  match x,y with
  | .reg l,.reg r => alias facts l r
  | _,_ => x == y

theorem same_read (h : sameWord facts a b = true) (holds : Holds facts slots) :
    readArg slots a = readArg slots b := by
  unfold sameWord at h
  split at h
  · simp only [readArg,same_value h holds]
  · rw [beq_iff_eq.mp h]

private theorem same_float (h : alias facts a b = true) (holds : Holds facts slots)
    (right : readFloat slots prec b = .ok v) : readFloat slots prec a = .ok v := by
  obtain ⟨x,found,ok⟩ := Result.bind_ok right
  cases x <;> try contradiction
  unfold readFloat
  rw [same_value h holds,found]
  simp only [bind,Except.bind] at ok ⊢
  split at ok <;> simp_all [pure,Except.pure,throw]

/-- Only read operands change homes. A call, address, result position or
    other effect must match literally. -/
private def matchesStorage (facts : Facts) (a b : Op) : Bool :=
  let eq := sameWord facts
  match b,a with
  | .init d x,.init e y => d == e && eq x y
  | .reverseRange d x y,.reverseRange e u v => d == e && eq x u && eq y v
  | .byteStore d x y l,.byteStore e u v r => d == e && decide (l = r) && eq x u && eq y v
  | .byteLoad d p x l,.byteLoad e q u r => d == e && p == q && decide (l = r) && eq x u
  | .load d p x,.load e q u
  | .borrowCell d p x,.borrowCell e q u | .exchange p x d,.exchange q u e => d == e && p == q && eq x u
  | _,_ => false

private def matchesWord (facts : Facts) (a b : Op) : Bool :=
  if a = b then true else
  let eq := sameWord facts
  match b,a with
  | .set d x,.set e y => d == e && eq x y
  | .bin f d x y,.bin g e u v => decide (f = g) && d == e && eq x u && eq y v
  | .select f d x y a' b',.select g e u v k j =>
    decide (f = g) && d == e && eq x u && eq y v && eq a' k && eq b' j
  | .cmp f x y,.cmp g u v => decide (f = g) && eq x u && eq y v
  | .divmod d r x y,.divmod e s u v => d == e && r == s && eq x u && eq y v
  | .scalar d (.ofWord p x),.scalar e (.ofWord q u) => d == e && decide (p = q) && eq x u
  | _,_ => false

private theorem words (h : matchesWord facts a b = true) (holds : Holds facts s) :
    runOp policy s m a = runOp policy s m b := by
  unfold matchesWord at h
  split at h
  · rename_i e; cases e; rfl
  · dsimp only at h
    split at h <;> try contradiction
    all_goals simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    all_goals first
      | obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,u⟩,v⟩,k⟩,j⟩ := h
        simp only [runOp,apply_ite (readArg s),same_read u holds,same_read v holds,same_read k holds,same_read j holds]
      | obtain ⟨⟨⟨rfl,rfl⟩,u⟩,v⟩ := h
        simp only [runOp,scalarResult,same_read u holds,same_read v holds]
      | obtain ⟨⟨rfl,u⟩,v⟩ := h
        simp only [runOp,scalarResult,same_read u holds,same_read v holds]
      | obtain ⟨⟨rfl,rfl⟩,u⟩ := h
        simp only [runOp,scalarResult,same_read u holds]
      | obtain ⟨rfl,u⟩ := h
        simp only [runOp,scalarResult,same_read u holds]

private theorem storage (h : matchesStorage facts a b = true) (holds : Holds facts s) :
    runOp policy s m a = runOp policy s m b := by
  unfold matchesStorage at h
  dsimp only at h
  split at h <;> try contradiction
  all_goals simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  all_goals first
    | obtain ⟨⟨⟨rfl,rfl⟩,u⟩,v⟩ := h
      simp only [runOp,same_read u holds,same_read v holds]
    | obtain ⟨⟨rfl,u⟩,v⟩ := h
      simp only [runOp,same_read u holds,same_read v holds]
    | obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,u⟩ := h
      simp only [runOp,same_read u holds]
    | obtain ⟨⟨rfl,rfl⟩,u⟩ := h
      simp only [runOp,same_read u holds]
    | obtain ⟨rfl,u⟩ := h
      simp only [runOp,same_read u holds]

private def windows (facts : Facts) : List CallWindow → List CallWindow → Bool
  | [],[] => true
  | w::ws,v::vs => w.position == v.position && sameWord facts w.start v.start &&
      sameWord facts w.count v.count && windows facts ws vs
  | _,_ => false

private theorem window_inputs (held : Holds facts s) (h : windows facts a b = true) :
    a.map (windowRead s) = b.map (windowRead s) := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [windows]
  | cons w ws ih =>
    cases b with
    | nil => cases h
    | cons v vs =>
      simp only [windows,Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨⟨⟨pos,start⟩,count⟩,rest⟩ := h
      simp only [List.map_cons,windowRead,pos,same_read start held,same_read count held,ih rest]

def matchesOp (facts : Facts) (a b : Op) : Bool :=
  match a,b with
  | .scalar d (.binary p f x y),.scalar e (.binary q g u v) =>
    d == e && decide (p = q) && decide (f = g) && alias facts x u && alias facts y v
  | .call n ts args ws,.call m us given vs =>
    n == m && decide (ts = us) && args == given && windows facts ws vs
  | _,_ => matchesWord facts a b || matchesStorage facts a b

theorem same_effect (h : matchesOp facts a b = true) (holds : Holds facts s)
    (ran : runOp policy s m b = .ok out) : runOp policy s m a = .ok out := by
  unfold matchesOp at h
  split at h
  · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,left⟩,right⟩ := h
    obtain ⟨_,produced,_⟩ := Result.bind_ok ran
    obtain ⟨_,u,tail⟩ := Result.bind_ok produced
    obtain ⟨_,v,_⟩ := Result.bind_ok tail
    simpa only [runOp,scalarResult,same_float left holds u,same_float right holds v,u,v] using ran
  · simp [runOp,throw] at ran
  · rcases Bool.or_eq_true_iff.mp h with scalar|address
    · exact (words scalar holds).trans ran
    · exact (storage address holds).trans ran

/-- Observation records the selected worker, type arguments, actual slot
    positions and values of each projected window. -/
theorem same_call (h : matchesOp facts a (.call n ts args ws) = true) (held : Holds facts s) :
    ∃ us, a = .call n ts args us ∧ us.map (windowRead s) = ws.map (windowRead s) ∧
      prepareCall s args us = prepareCall s args ws := by
  unfold matchesOp at h
  split at h
  · contradiction
  · rename_i eq
    cases eq
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,bounds⟩ := h
    have eq := window_inputs held bounds
    exact ⟨_,rfl,eq,prepare_congr _ _ eq⟩
  · simp [matchesWord,matchesStorage] at h
    exact ⟨ws,h,rfl,rfl⟩

theorem same_request (h : matchesOp facts a b = true) (eligible : Provider.canRefuse b = true) : a = b := by
  rcases denial eligible with allocation | rfl
  · unfold Provider.allocation at allocation
    split at allocation <;> first | contradiction | simpa [matchesOp,matchesWord,matchesStorage] using h
  · simpa [matchesOp,matchesWord,matchesStorage] using h

end Vive.Compiler.Correspondence.Frame.Homes
