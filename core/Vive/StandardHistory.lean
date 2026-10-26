import Vive.StandardFrontend

/-! Observe the selected instruction on each scheduler turn of a mixed executable.
An allocation's identity comes from the destination before that operation. The
observer consults neither release receipts nor the resulting allocator counters. -/
namespace Vive.StandardHistory

open Vive.Language
open Vive.Standard (Op Cut Local Event Shared)

def heapTree : Machine Local Cut → Machine System.State System.Cut
  | .active f pc x => .active f pc x.1.1
  | .returned b x => .returned b x.1.1
  | .calling f y n k saved child => .calling f y n k.1.1 saved.1.1 (heapTree child)
  | .joining f y n k l r => .joining f y n k.1.1 (heapTree l) (heapTree r)

abbrev rows (s : Machine Local Cut) := System.allRows (heapTree s)

def birthsOf (op : Op) (x : Local) (b : Bool) : List System.Identity :=
  match op with
  | .inl (.system s) => System.opBirth s x.1.1 b
  | _ => []

private theorem left_next {a : Runtime X A C E G} {d : Runtime Y B D F H}
    (h : (Link.runtime a d).prim (.inl op) (x,y) (g,w) (e,f) = some (.next arm out globals)) :
    a.prim op x g e = some (.next arm out.1 globals.1) ∧ out.2 = y := by
  rw [Link.left_effect] at h
  rcases Option.map_eq_some'.mp h with ⟨val,raw,eq⟩
  cases val with
  | wait => cases eq
  | next b z s => cases eq; exact ⟨raw,rfl⟩

private theorem right_local {a : Runtime X A C E G} {d : Runtime Y B D F H}
    (h : (Link.runtime a d).prim (.inr op) (x,y) (g,w) (e,f) = some (.next arm out globals)) :
    out.1 = x := by
  rw [Link.right_effect] at h
  rcases Option.map_eq_some'.mp h with ⟨val,_,eq⟩
  cases val with
  | wait => cases eq
  | next b z s => cases eq; rfl

private theorem putWord_births (rows : System.State) (i : Nat) (v : System.Word) :
    (System.born (System.putWord rows i v)).Perm (System.born rows) := by
  cases hi : rows[i]? with
  | none => rw [System.putWord, List.modify_eq_self (List.getElem?_eq_none_iff.mp hi)]
  | some row =>
    have raw : System.exec (.set i (.lit v)) rows false = some (true, System.putWord rows i v) := by
      simp [System.exec, hi, System.Arg.eval]
    simpa [System.opBirth] using System.exec_births raw

private def baseBirthsOf (op : LinkProgram.Op) (rows : System.State) (b : Bool) :=
  match op with | .system s => System.opBirth s rows b | _ => []

private theorem base_births (cap : Nat) {op : LinkProgram.Op} {rows : System.State}
    (raw : (LinkProgram.runtime cap).prim op (rows,ch) ((),queue) (env,io) =
      some (.next b y h)) :
    (System.born y.1).Perm
      (System.born rows ++ baseBirthsOf op rows b) := by
  cases op with
  | system op =>
    have ran := (left_next (a := System.runtime) (d := Channel.runtime cap) (f := io) raw).1
    change (System.exec op rows env).map _ = _ at ran
    obtain ⟨⟨k,z⟩,exec,eq⟩ := Option.map_eq_some'.mp ran
    cases eq
    exact System.exec_births exec
  | channel op =>
    have same := right_local (a := System.runtime) (d := Channel.runtime cap) (e := env) raw
    simp [baseBirthsOf,same]
  | sendWord block i =>
    cases word : System.getWord? rows i with
    | none => simp [LinkProgram.runtime, word] at raw
    | some val =>
      simp only [LinkProgram.runtime, word, Option.bind_some] at raw
      have same := right_local (a := System.runtime) (d := Channel.runtime cap) (e := env) raw
      simp [baseBirthsOf,same]
  | recvWord block i =>
    cases ran : (Channel.runtime cap).prim (.recv block .word) ch queue io with
    | none => simp [LinkProgram.runtime, Link.right_effect, ran] at raw
    | some eff =>
      cases eff with
      | wait => simp [LinkProgram.runtime, Link.right_effect, ran] at raw; cases raw
      | next result loc global =>
        cases result with
        | false =>
          simp [LinkProgram.runtime, Link.right_effect, ran] at raw
          change some (Effect.next false (rows,loc) ((),global)) = _ at raw
          cases raw
          simp [baseBirthsOf]
        | true =>
          simp [LinkProgram.runtime, Link.right_effect, ran] at raw
          change (do
            let .word v ← loc.last | none
            some (Effect.next true (System.putWord rows i v, loc) ((),global))) = _ at raw
          cases last : loc.last with
          | none => simp [last] at raw
          | some val =>
            cases val <;> simp [last] at raw
            obtain ⟨rfl,rfl,rfl⟩ := raw
            simpa [baseBirthsOf] using putWord_births rows i _

theorem primitive_births {cap : Nat} {tk : Publish.Ticket bits} {op x g env b y h}
    (raw : (Standard.runtime cap tk).prim op x g env = some (.next b y h)) :
    (System.born y.1.1).Perm (System.born x.1.1 ++ birthsOf op x b) := by
  obtain ⟨⟨rows,ch⟩,rest⟩ := x
  obtain ⟨⟨_,queue⟩,g⟩ := g
  obtain ⟨⟨ev,io⟩,env⟩ := env
  cases op with
  | inl op =>
    have ran := (left_next raw).1
    cases op <;> exact base_births cap ran
  | inr op =>
    have same := right_local raw
    simp [birthsOf,same]

section History

variable {cap : Nat} {tk : Publish.Ticket bits}

private theorem link_split_left {a : Runtime X A C E G} {b : Runtime Y B K F W}
    (h : (Link.runtime a b).split k x = some (l,r)) : a.split k.1 x.1 = some (l.1,r.1) := by
  cases sa : a.split k.1 x.1 with
  | none => change (a.split k.1 x.1 >>= _) = _ at h; simp [sa] at h
  | some p =>
    cases sb : b.split k.2 x.2 with
    | none => change (a.split k.1 x.1 >>= _) = _ at h; simp [sa,sb] at h
    | some q =>
      change (a.split k.1 x.1 >>= _) = _ at h
      simp [sa,sb] at h
      rcases h with ⟨rfl,rfl⟩
      rfl

private theorem link_join_left {a : Runtime X A C E G} {b : Runtime Y B K F W}
    (h : (Link.runtime a b).join k l r = some x) : a.join k.1 l.1 r.1 = some x.1 := by
  change (a.join k.1 l.1 r.1 >>= _) = _ at h
  cases sa : a.join k.1 l.1 r.1 <;> cases sb : b.join k.2 l.2 r.2 <;> simp [sa,sb] at h
  subst x
  rfl

private theorem split_rows (h : (Standard.runtime cap tk).split k x = some (l,r)) :
    l.1.1 ++ r.1.1 = x.1.1 := by
  have first : (LinkProgram.runtime cap).split k.1 x.1 = some (l.1,r.1) := link_split_left h
  have heap : System.divide k.1.1 x.1.1 = some (l.1.1,r.1.1) := link_split_left first
  unfold System.divide at heap
  split at heap <;> simp at heap
  obtain ⟨a,b⟩ := heap
  rw [← a, ← b, List.take_append_drop]

private theorem join_rows (h : (Standard.runtime cap tk).join k l r = some x) :
    x.1.1 = l.1.1 ++ r.1.1 := by
  have first : (LinkProgram.runtime cap).join k.1 l.1 r.1 = some x.1 := link_join_left h
  have heap : some (l.1.1 ++ r.1.1) = some x.1.1 := link_join_left first
  exact (Option.some.inj heap).symm

private def instrBirth (cap : Nat) (tk : Publish.Ticket bits) (i : Instr Op Cut) (x : Local)
    (g : Shared bits) (env : Event) : List System.Identity :=
  match i with
  | .prim op .. => match (Standard.runtime cap tk).prim op x g env with
    | some (.next b ..) => birthsOf op x b
    | _ => []
  | _ => []

/-- At most one instruction is observed per turn, also under nested calls and forks. -/
def stepBirth (cap : Nat) (tk : Publish.Ticket bits) (p : Image Op Cut) (turn : Turn Event)
    (g : Shared bits) : Machine Local Cut → List System.Identity
  | .active f pc x => ((fetch p f pc).map (fun i => instrBirth cap tk i x g turn.env)).getD []
  | .returned .. => []
  | .calling _ _ _ _ _ c => if c.result?.isSome then [] else stepBirth cap tk p turn g c
  | .joining _ _ _ _ l r =>
    let next := {turn with path := turn.path.tail}
    if (l.results r).isSome then []
    else if turn.path.head? == some false then stepBirth cap tk p next g r else stepBirth cap tk p next g l

/-- Chronological successful allocations observed when replaying the actual mixed runtime. -/
def history (cap : Nat) (tk : Publish.Ticket bits) (p : Image Op Cut) (s : Machine Local Cut)
    (g : Shared bits) : List (Turn Event) → List System.Identity
  | [] => []
  | turn :: tail => match step (Standard.runtime cap tk) p turn s g with
    | none => []
    | some (t,h) => stepBirth cap tk p turn g s ++ history cap tk p t h tail

private theorem dispatch_births {i : Instr Op Cut}
    (h : dispatch (Standard.runtime cap tk) turn f pc x g i = some (t,out)) :
    (System.born (rows t)).Perm (System.born x.1.1 ++ instrBirth cap tk i x g turn.env) := by
  cases i with
  | prim op yes no =>
    obtain ⟨effect,called,done⟩ := Option.bind_eq_some.mp h
    cases effect with
    | wait => cases done; simp [rows,heapTree,System.allRows,instrBirth,called]
    | next b y h => cases done; simpa [rows,heapTree,System.allRows,instrBirth,called] using primitive_births called
  | call cut fn yes no | fork cut fn fn' yes no =>
    obtain ⟨⟨l,r⟩,parts,done⟩ := Option.bind_eq_some.mp h
    cases done
    simp [rows,heapTree,System.allRows,instrBirth,split_rows parts]
  | jump | ret | tail | branch => cases h; simp [rows,heapTree,System.allRows,instrBirth]

theorem result_rows {s : Machine Local Cut} (h : s.result? = some (b,x)) : rows s = x.1.1 := by
  cases s <;> simp [Machine.result?] at h
  rw [← h.2]
  rfl

private theorem results_rows {l r : Machine Local Cut} (h : l.results r = some ((bl,x),(br,y))) :
    rows l = x.1.1 ∧ rows r = y.1.1 := by
  cases hl : l.result? <;> cases hr : r.result? <;> simp [Machine.results,hl,hr] at h
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨result_rows hl,result_rows hr⟩

private theorem append_frame {x y : System.State} {ev : List System.Identity}
    (h : (System.born y).Perm (System.born x ++ ev)) (fr : System.State) :
    (System.born (y ++ fr)).Perm (System.born (x ++ fr) ++ ev) := by
  simp only [System.born_append, List.append_assoc]
  exact (h.append_right _).trans (by simpa only [List.append_assoc] using
    (List.perm_append_comm (l₁ := ev) (l₂ := System.born fr)).append_left (System.born x))

private theorem prepend_frame {x y : System.State} {ev : List System.Identity}
    (h : (System.born y).Perm (System.born x ++ ev)) (fr : System.State) :
    (System.born (fr ++ y)).Perm (System.born (fr ++ x) ++ ev) := by
  simpa only [System.born_append, List.append_assoc] using h.append_left (System.born fr)

private theorem step_births (ran : step (Standard.runtime cap tk) p turn s g = some (t,h)) :
    (System.born (rows t)).Perm (System.born (rows s) ++ stepBirth cap tk p turn g s) := by
  induction s generalizing turn t g h with
  | active f pc x =>
    obtain ⟨i,hf,done⟩ := Option.bind_eq_some.mp ran
    simpa [rows,heapTree,System.allRows,stepBirth,hf] using dispatch_births done
  | returned => cases ran; simp [stepBirth]
  | calling f yes no k frame c ih =>
    cases hn : c.result? with
    | some pair =>
      obtain ⟨flag,x⟩ := pair
      simp only [step,hn] at ran
      obtain ⟨z,joined,done⟩ := Option.bind_eq_some.mp ran
      cases done
      change (System.born z.1.1).Perm (System.born (rows c ++ frame.1.1) ++ _)
      simp [stepBirth,hn,result_rows hn,join_rows joined]
    | none =>
      simp only [step,hn] at ran
      obtain ⟨⟨u,v⟩,one,done⟩ := Option.bind_eq_some.mp ran
      cases done
      simpa [stepBirth,hn,rows,heapTree,System.allRows] using append_frame (ih one) frame.1.1
  | joining f yes no k l r il ir =>
    cases ready : l.results r with
    | some pair =>
      obtain ⟨⟨bl,x⟩,⟨br,y⟩⟩ := pair
      obtain ⟨hl,hr⟩ := results_rows ready
      simp only [step,ready] at ran
      obtain ⟨z,joined,done⟩ := Option.bind_eq_some.mp ran
      cases done
      change (System.born z.1.1).Perm (System.born (rows l ++ rows r) ++ _)
      simp [stepBirth,ready,hl,hr,join_rows joined]
    | none =>
      simp only [step,ready] at ran
      split at ran <;> rename_i dir <;> obtain ⟨⟨u,v⟩,one,done⟩ := Option.bind_eq_some.mp ran <;> cases done
      · simpa [stepBirth,ready,dir,rows,heapTree,System.allRows] using prepend_frame (ir one) (rows l)
      · simpa [stepBirth,ready,dir,rows,heapTree,System.allRows] using append_frame (il one) (rows r)

theorem run_births (hr : run (Standard.runtime cap tk) p s g ts = some (t,h)) :
    (System.born (rows t)).Perm (System.born (rows s) ++ history cap tk p s g ts) := by
  induction ts generalizing s g with
  | nil => cases hr; simp [history]
  | cons turn tail ih =>
    obtain ⟨⟨u,v⟩,one,rest⟩ := Option.bind_eq_some.mp hr
    simpa only [history,one,List.append_assoc] using
      (ih rest).trans ((step_births one).append_right (history cap tk p u v tail))

end History

/-- Empty banks contribute no prior epochs. The counts now name exactly the
allocations observed in the selected source instruction stream. -/
theorem initial_history {p : Image Op Cut} {schedule : List (Turn Event)} {n id f}
    (hr : run (Standard.runtime 1 Standard.ticket) p (.active f 0 (Standard.initial n id))
      Standard.shared schedule = some (s,g)) :
    (System.born (rows s)).Perm (history 1 Standard.ticket p (.active f 0 (Standard.initial n id))
      Standard.shared schedule) := by
  simpa [rows,heapTree,System.allRows,Standard.initial] using run_births hr

private theorem rep_custody (h : System.Rep d t x) : System.Custody d x :=
  ⟨h.bankPerm, h.unique, h.accounted⟩

private theorem join_custody {d l r : List Nat} (family : d.Perm (l ++ r) ∧ d.Nodup)
    (hl : System.Custody l xs) (hr : System.Custody r ys) : System.Custody d (xs ++ ys) := by
  exact ⟨by simpa [System.banks] using (hl.names.append hr.names).trans family.1.symm,
    family.2, fun x h => (List.mem_append.mp h).elim (hl.good x) (hr.good x)⟩

theorem typed_custody {id : Nat} (typed : Typed Standard.rules (Standard.model cap tk id) p d g exits s) :
    System.Custody d.1.1 (rows s) := by
  induction typed with
  | active _ _ rep => exact rep_custody rep.1.1
  | returned rep => exact rep_custody rep.1.1
  | weaken _ _ ih => exact ih
  | calling _ family frame _ _ ih =>
    exact join_custody family.1.1 ih (rep_custody frame.1.1)
  | joining _ family _ _ _ ih jh =>
    exact join_custody family.1.1 ih jh

structure HeapPrefix (s : Machine Standard.Local Standard.Cut) (issued : List System.Identity) : Prop where
  tracked : ((rows s).flatMap System.Row.tracked).Perm issued
  once : ((rows s).flatMap System.Row.tracked).Nodup
  separate : System.ForkSafe (heapTree s)

theorem HeapPrefix.issued_once (hp : HeapPrefix s issued) : issued.Nodup :=
  hp.tracked.nodup_iff.mp hp.once

/-- Release the heap rows on the whole control tree at this prefix. -/
def HeapUnwind (s : Machine Standard.Local Standard.Cut) (issued : List System.Identity) : Prop :=
  let receipts := (System.unwind (heapTree s)).flatMap System.Row.terminalIds
  receipts.Perm issued ∧ receipts.Nodup

theorem HeapPrefix.unwind (hp : HeapPrefix s issued) : HeapUnwind s issued := by
  unfold HeapUnwind
  rw [System.unwind_rows, List.flatMap_map]
  exact ⟨hp.tracked, hp.once⟩

/-- Both exit labels must close every service capability. Every completed heap
release matches one successful allocation in the raw schedule, including those
made under nested calls and forks. -/
structure Returned (id : Nat) (issued : List System.Identity) (x : Standard.Local)
    (g : Standard.Shared 3) : Prop extends Standard.Closed Standard.ticket id x g where
  receipts : (x.1.1.flatMap System.Row.terminalIds).Perm issued

theorem executable_safe_history {p : StandardFrontend.Checked} (e : StandardFrontend.Executable p)
    (id : Nat) (turns : List (Turn Standard.Event)) :
    let n := e.decl.entry.1.1.length
    let start : Machine Standard.Local Standard.Cut := .active e.mainId 0 (Standard.initial n id)
    let issued := history 1 Standard.ticket p.image start Standard.shared turns
    let model := Standard.model 1 Standard.ticket id
    ∃ s g, run (Standard.runtime 1 Standard.ticket) p.image start Standard.shared turns = some (s,g) ∧
      model.world g ∧ HeapPrefix s issued ∧ ∀ b x, s.result? = some (b,x) →
        model.rep (Standard.territory n) (pick e.decl.exits b) x g ∧ Returned id issued x g := by
  let n := e.decl.entry.1.1.length
  let expected : Standard.Ctx :=
    ((List.replicate n .vacant, .both), some .root, some (.live .fresh))
  have fresh : e.decl.entry = expected := e.fresh
  have init : (Standard.model 1 Standard.ticket id).rep (Standard.territory n)
      expected (Standard.initial n id) Standard.shared :=
    ⟨⟨System.initial_rep n, ⟨rfl, fun _ h => h, fun _ _ => rfl, by simp [Standard.initial]⟩⟩,
      Frame.Rep.held True.intro, Frame.Rep.held ⟨rfl,rfl,rfl,rfl⟩⟩
  have world : (Standard.model 1 Standard.ticket id).world Standard.shared :=
    ⟨⟨True.intro,Channel.initial_valid _ _⟩,Publish.empty_valid _,⟨by decide,Or.inl rfl⟩⟩
  obtain ⟨s,g,ran,typed,good,fin⟩ := checked_run (Standard.laws 1 Standard.ticket id)
    p.admitted e.lookup (fresh ▸ init) world turns
  rw [p.sameInstructions] at ran
  have custody := typed_custody typed
  have unique := custody.names.nodup_iff.mpr custody.unique
  have actual := initial_history ran
  refine ⟨s,g,ran,good,⟨(System.global_accounted custody.good).trans actual,
    System.global_nodup custody.good unique, System.forkSafe_of_banks _ unique⟩,?_⟩
  intro b x out
  obtain ⟨released,closed,observed,settled⟩ := e.terminal b
  have rep := fin b x out
  have ok := Standard.closed_return rep good released closed observed settled
  have same := result_rows out
  exact ⟨rep, ⟨ok,ok.released.trans (same ▸ actual)⟩⟩

end Vive.StandardHistory
