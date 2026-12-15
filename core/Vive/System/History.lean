import Vive.System.State

/-! The raw executor emits no runtime log. Independently replay the selected
    instruction to record exactly the successful allocation events, and compare
    those events with all bank counters at every prefix. -/

namespace Vive.System

open Vive.Language

abbrev Identity := Nat × Nat

def issuer (r : Row) : Identity := (r.bank, r.next)
def issuers (x : State) := x.map issuer
def born (x : State) := x.flatMap Row.acquired

def allRows : Machine State Cut → State
  | .active _ _ x | .returned _ x => x
  | .calling _ _ _ _ frame child => allRows child ++ frame
  | .joining _ _ _ _ left right => allRows left ++ allRows right

/-- On successful allocation, the destination counter advances by one. -/
def afterIssue (op : Op) (b : Bool) (x : State) : State :=
  match op, b with
  | .allocate dst _, true => x.modify dst fun r => {r with next := r.next + 1}
  | _, _ => x

/-- Primitive events are read off the opcode, its actual outcome, and the
    destination's counter *before* executing it. -/
def opBirth (op : Op) (x : State) (b : Bool) : List Identity :=
  match op, b with
  | .allocate dst _, true => (x[dst]?.map issuer).toList
  | _, _ => []

private theorem set_issuer {x : State} (hx : x[i]? = some r) {out : Row}
    (hs : issuer out = issuer r) : issuers (x.set i out) = issuers x := by
  have found : (issuers x)[i]? = some (issuer r) := by simp [issuers, hx]
  obtain ⟨hi, h⟩ := List.getElem?_eq_some_iff.mp found
  change (x.set i out).map issuer = issuers x
  rw [List.map_set, hs]
  change (issuers x).set i _ = issuers x
  rw [← h, List.set_getElem_self hi]

private theorem value_issuers (x : State) (i : Nat) (v : Val) :
    issuers (putValue x i v) = issuers x := by
  cases hx : x[i]? with
  | none =>
    have bound := List.getElem?_eq_none_iff.mp hx
    rw [putValue, List.modify_eq_self bound]
  | some row =>
    rw [putValue, modify_eq_set_of_slot hx]
    exact set_issuer hx rfl

private theorem word_issuers (x : State) (i : Nat) (v : Word) :
    issuers (putWord x i v) = issuers x := value_issuers x i (.word v)

private theorem overwrite_issuers (updates : List (Nat × Val)) (x : State) :
    issuers (overwrite updates x) = issuers x := by
  induction updates generalizing x with
  | nil => rfl
  | cons p rest ih => exact (ih (putValue x p.1 p.2)).trans (value_issuers x p.1 p.2)

private theorem write_issuer (h : Row.write? r i w = some out) : issuer out = issuer r := by
  cases hv : r.val <;> simp [Row.write?, hv] at h
  obtain ⟨_, rfl⟩ := h
  rfl

private theorem close_issuer (h : Row.close? r = some out) : issuer out = issuer r := by
  cases hv : r.val <;> simp [Row.close?, hv] at h
  subst out
  rfl

private theorem restore_issuer (h : Row.restore? r = some (w,out)) : issuer out = issuer r := by
  cases hs : r.saved <;> simp [Row.restore?, hs] at h
  obtain ⟨_, rfl⟩ := h
  rfl

private theorem views_issuer (h : runView? p r dir = some out) : issuer out = issuer r := by
  cases hv : r.val <;> simp [runView?, hv] at h
  obtain ⟨_, _, _, rfl⟩ := h
  rfl

private theorem swap_issuers {x : State} {i j : Nat} (hi : x[i]? = some a)
    (hj : x[j]? = some b) :
    (issuers ((x.set i {b with val := .vacant}).set j a)).Perm (issuers x) := by
  obtain ⟨iIn, aEq⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨jIn, bEq⟩ := List.getElem?_eq_some_iff.mp hj
  have swapped : ((x.set i b).set j a).Perm x := by
    simpa [aEq, bEq] using List.set_set_perm iIn jIn
  simpa [issuers, List.map_set, issuer] using swapped.map issuer

theorem exec_issuers (hr : exec op x env = some (b,y)) :
    (issuers y).Perm (issuers (afterIssue op b x)) := by
  cases op with
  | variant v =>
    obtain ⟨⟨_,_⟩,_,eq⟩ := Option.map_eq_some'.mp (show v.exec x = some (b,y) from hr)
    cases eq
    simp [afterIssue,overwrite_issuers]
  | set d a =>
    cases hd : x[d]? <;> cases ha : a.eval x <;> simp [exec, hd, ha] at hr
    obtain ⟨rfl, rfl⟩ := hr
    simp [afterIssue, word_issuers]
  | ctz d a =>
    cases hd : x[d]? <;> cases ha : a.eval x <;> simp [exec, hd, ha] at hr
    obtain ⟨rfl, rfl⟩ := hr
    simp [afterIssue, word_issuers]
  | bin f d a c =>
    cases hd : x[d]? <;> cases ha : a.eval x <;> cases hc : c.eval x <;> simp [exec, hd, ha, hc] at hr
    obtain ⟨rfl, rfl⟩ := hr
    simp [afterIssue, word_issuers]
  | test c a v =>
    cases ha : a.eval x <;> cases hv : v.eval x <;> simp [exec, ha, hv] at hr
    obtain ⟨rfl, rfl⟩ := hr
    simp [afterIssue]
  | allocate d size =>
    cases ha : size.eval x <;> cases hd : x[d]? <;> simp [exec, ha, hd] at hr
    rename_i n r
    cases env <;> simp [Row.alloc?] at hr <;> obtain ⟨rfl,rfl⟩ := hr
    · exact .refl _
    · simp [afterIssue, modify_eq_set_of_slot hd, issuers, issuer]
  | grow s n =>
    cases hn : n.eval x <;> cases hs : x[s]? <;> simp [exec, hn, hs] at hr
    rename_i len r
    cases tag : r.val <;> simp [tag, Val.kind] at hr
    rename_i e cells
    cases env <;> simp [Row.grow?, tag] at hr <;> obtain ⟨rfl,rfl⟩ := hr
    · exact .refl _
    · exact (set_issuer (out := {r with val := .owner e (cells ++ Array.replicate (len.toNat - cells.size) 0)})
        hs rfl) ▸ List.Perm.refl _
  | load d s idx =>
    cases ha : idx.eval x <;> cases hs : x[s]? <;> simp [exec, ha, hs] at hr
    rename_i i r
    by_cases tag : r.val.kind = .owner
    · cases hd : r.read? i.toNat <;> simp [tag, hd] at hr <;> obtain ⟨rfl, rfl⟩ := hr <;>
        simp [afterIssue, word_issuers]
    · simp [tag] at hr
  | store s idx w =>
    cases ha : idx.eval x <;> cases hw : w.eval x <;> cases hs : x[s]? <;> simp [exec, ha, hw, hs] at hr
    rename_i i v r
    by_cases tag : r.val.kind = .owner
    · cases hw' : r.write? i.toNat v with
      | none => simp [tag, hw'] at hr; obtain ⟨rfl,rfl⟩ := hr; exact .refl _
      | some out =>
        simp [tag, hw'] at hr
        obtain ⟨rfl,rfl⟩ := hr
        simp [afterIssue, set_issuer hs (write_issuer hw')]
    · simp [tag] at hr
  | copy d off s start count =>
    cases hd : x[d]? <;> cases hs : x[s]? <;> cases hi : off.eval x <;>
      cases hj : start.eval x <;> cases hn : count.eval x <;> simp [exec, hd, hs, hi, hj, hn] at hr
    rename_i dst src i j n
    by_cases tags : dst.val.kind = .owner ∧ src.val.kind = .owner
    · cases hc : dst.copy? src i.toNat j.toNat n.toNat with
      | none => simp [tags.1, tags.2, hc] at hr; obtain ⟨rfl,rfl⟩ := hr; exact .refl _
      | some out =>
        simp [tags.1, tags.2, hc] at hr
        obtain ⟨rfl,rfl⟩ := hr
        obtain ⟨_, _, _, _, ho⟩ := copy_owner hc
        have same : issuer out = issuer dst := by rw [ho]; rfl
        simp [afterIssue, set_issuer hd same]
    · simp [tags] at hr
  | move s d =>
    cases hs : x[s]? <;> cases hd : x[d]? <;> simp [exec, hs, hd] at hr
    obtain ⟨rfl,rfl⟩ := hr
    exact swap_issuers hs hd
  | release s =>
    cases hs : x[s]? <;> simp [exec, hs] at hr
    rename_i r
    cases hc : r.close? <;> simp [hc] at hr
    obtain ⟨rfl,rfl⟩ := hr
    simp [afterIssue, set_issuer hs (close_issuer hc)]
  | clear s =>
    cases hs : x[s]? <;> simp [exec, hs] at hr
    rename_i r
    obtain ⟨rfl,rfl⟩ := hr
    simp [afterIssue, set_issuer (out := {r with val := .vacant}) hs rfl]
  | cleanup =>
    change some (true,x.map Row.kill) = some (b,y) at hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
    simp [afterIssue, issuers, issuer, Row.kill, Function.comp_def] <;> exact .refl _
  | save s a =>
    cases hs : x[s]? <;> cases ha : a.eval x <;> simp [exec, hs, ha] at hr
    rename_i r v
    obtain ⟨rfl,rfl⟩ := hr
    simp [afterIssue, set_issuer (out := r.save v) hs rfl]
  | restore d s =>
    cases hs : x[s]? <;> simp [exec, hs] at hr
    rename_i r
    cases hp : r.restore? with
    | none => simp [hp] at hr; obtain ⟨rfl, rfl⟩ := hr; exact .refl _
    | some pair =>
      obtain ⟨v,out⟩ := pair
      simp [hp] at hr
      obtain ⟨rfl,rfl⟩ := hr
      simp [afterIssue, word_issuers, set_issuer hs (restore_issuer hp)]
  | views s p =>
    cases hs : x[s]? <;> simp [exec, hs] at hr
    rename_i r
    by_cases tag : r.val.kind = .owner
    · cases hv : runView? p r env with
      | none => simp [tag,hv] at hr; obtain ⟨rfl,rfl⟩ := hr; exact .refl _
      | some out =>
        simp [tag,hv] at hr
        obtain ⟨rfl,rfl⟩ := hr
        simp [afterIssue, set_issuer hs (views_issuer hv)]
    · simp [tag] at hr

@[simp] theorem born_append (x y : State) : born (x ++ y) = born x ++ born y :=
  List.flatMap_append

@[simp] theorem initial_born (n : Nat) : born (initial n) = [] := by
  simp [born, initial, List.flatMap_map, Function.comp_def, Row.empty, Row.acquired]

private theorem exchange (a b c : List α) : (a ++ b ++ c).Perm (a ++ c ++ b) := by
  simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := b) (l₂ := c)).append_left a

private theorem set_births {x : State} {i : Nat} {old out : Row} {extra : List Identity}
    (hx : x[i]? = some old) (added : out.acquired.Perm (old.acquired ++ extra)) :
    (born (x.set i out)).Perm (born x ++ extra) := by
  induction x generalizing i with
  | nil => simp at hx
  | cons head xs ih =>
    cases i with
    | zero =>
      obtain rfl : head = old := by simpa using hx
      exact (added.append_right (born xs)).trans (exchange _ _ _)
    | succ i =>
      have child := ih (show xs[i]? = some old from hx)
      change (head.acquired ++ born (xs.set i out)).Perm ((head.acquired ++ born xs) ++ extra)
      simpa only [List.append_assoc] using child.append_left head.acquired

private theorem afterIssue_births (op : Op) (x : State) (b : Bool) :
    (born (afterIssue op b x)).Perm (born x ++ opBirth op x b) := by
  cases op <;> cases b <;> simp [afterIssue, opBirth]
  rename_i dst size
  cases hd : x[dst]? with
  | none =>
    have bound := List.getElem?_eq_none_iff.mp hd
    simp [List.modify_eq_self bound, hd]
  | some r =>
    rw [modify_eq_set_of_slot hd]
    apply set_births hd
    simp [Row.acquired, List.range_succ, issuer]

/-- All successful raw primitive steps preserve the exact set of births,
    extending it by one exactly when an allocation succeeds. -/
theorem exec_births (h : exec op x env = some (b,y)) :
    (born y).Perm (born x ++ opBirth op x b) := by
  have counters := (exec_issuers h).flatMap_right
    (fun z => (List.range z.2).map (Prod.mk z.1))
  simp only [issuers, List.flatMap_map] at counters
  exact counters.trans (afterIssue_births op x b)

private def instrBirth (i : Instr Op Cut) (x : State) (env : Bool) : List Identity :=
  match i with
  | .prim op _ _ => ((exec op x env).map fun result => opBirth op x result.1).getD []
  | _ => []

/-- Locate the instruction selected by a *single* scheduler turn. Returning a
    completed child or joining completed siblings emits no allocation event. -/
def stepBirth (p : Image Op Cut) (turn : Turn Bool) : Machine State Cut → List Identity
  | .active f pc x => ((fetch p f pc).map (fun i => instrBirth i x turn.env)).getD []
  | .returned .. => []
  | .calling _ _ _ _ _ c =>
    if c.result?.isSome then [] else stepBirth p turn c
  | .joining _ _ _ _ left right =>
    let next := {turn with path := turn.path.tail}
    if (left.results right).isSome then []
    else if turn.path.head? == some false then stepBirth p next right else stepBirth p next left

private theorem divide_rows {k : Nat} {x y z : State} (h : divide k x = some (y,z)) :
    y ++ z = x := by
  unfold divide at h
  split at h <;> simp at h
  obtain ⟨rfl,rfl⟩ := h
  exact List.take_append_drop _ _

private theorem dispatch_births {i : Instr Op Cut}
    (h : dispatch runtime turn f pc x () i = some (t,())) :
    (born (allRows t)).Perm (born x ++ instrBirth i x turn.env) := by
  cases i with
  | step op yes no =>
    cases hr : exec op x turn.env with
    | none => simp [dispatch, runtime, hr] at h
    | some pair =>
      obtain ⟨b,y⟩ := pair
      simp [dispatch, runtime, hr] at h
      subst t
      simpa [allRows, instrBirth, hr] using exec_births hr
  | call cut fn yes no =>
    cases hd : divide cut x with
    | none => simp [dispatch, runtime, hd] at h
    | some pair =>
      obtain ⟨a,frame⟩ := pair
      simp [dispatch, runtime, hd] at h
      subst t
      simp only [allRows, instrBirth, List.append_nil]
      rw [divide_rows hd]
  | fork cut lf rf yes no =>
    cases hd : divide cut x with
    | none => simp [dispatch, runtime, hd] at h
    | some pair =>
      obtain ⟨l,r⟩ := pair
      simp [dispatch, runtime, hd] at h
      subst t
      simp only [allRows, instrBirth, List.append_nil]
      rw [divide_rows hd]
  | jump | branch | ret | tail =>
    simp [dispatch] at h
    subst t
    simp [allRows, instrBirth]

private theorem result_rows {s : Machine State Cut} (h : s.result? = some (b,x)) :
    allRows s = x := by
  cases s <;> simp [Machine.result?] at h
  exact h.2

private theorem results_rows {l r : Machine State Cut}
    (h : l.results r = some ((bl,x),(br,y))) : allRows l = x ∧ allRows r = y := by
  cases hl : l.result? <;> cases hr : r.result? <;> simp [Machine.results, hl, hr] at h
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨result_rows hl, result_rows hr⟩

private theorem frame_after {x y : State} {event : List Identity}
    (h : (born y).Perm (born x ++ event)) (frame : State) :
    (born (y ++ frame)).Perm (born (x ++ frame) ++ event) := by
  simp only [born_append]
  exact (h.append_right _).trans (exchange _ _ _)

private theorem frame_before {x y : State} {event : List Identity}
    (h : (born y).Perm (born x ++ event)) (frame : State) :
    (born (frame ++ y)).Perm (born (frame ++ x) ++ event) := by
  simpa only [born_append, List.append_assoc] using h.append_left (born frame)

theorem step_births {s t : Machine State Cut} {p : Image Op Cut} {turn : Turn Bool}
    (h : step runtime p turn s () = some (t,())) :
    (born (allRows t)).Perm (born (allRows s) ++ stepBirth p turn s) := by
  induction s generalizing t turn with
  | active f pc x =>
    cases hf : fetch p f pc with
    | none => simp [step, hf] at h
    | some i =>
      simp [step, hf] at h
      simpa [allRows, stepBirth, hf] using dispatch_births h
  | returned b x =>
    simp [step] at h
    subst t
    simp [stepBirth]
  | calling f yes no cut frame c ih =>
    cases done : c.result? with
    | some pair =>
      obtain ⟨flag,x⟩ := pair
      simp [step, done, runtime] at h
      subst t
      simp [allRows, stepBirth, done, result_rows done]
    | none =>
      cases one : step runtime p turn c () with
      | none => simp [step, done, one] at h
      | some pair =>
        obtain ⟨c',⟨⟩⟩ := pair
        simp [step, done, one] at h
        subst t
        simpa only [allRows, stepBirth, done, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte] using frame_after (ih one) frame
  | joining f yes no cut l r il ir =>
    cases ready : l.results r with
    | some pair =>
      obtain ⟨⟨bl,x⟩,⟨br,y⟩⟩ := pair
      obtain ⟨left,right⟩ := results_rows ready
      simp [step, ready, runtime] at h
      subst t
      simp [allRows, stepBirth, ready, left, right]
    | none =>
      let next := {turn with path := turn.path.tail}
      by_cases right : turn.path.head? == some false
      · cases one : step runtime p next r () with
        | none =>
          dsimp [next] at one
          simp [step, ready, right, one] at h
        | some pair =>
          obtain ⟨r',⟨⟩⟩ := pair
          dsimp [next] at one
          simp [step, ready, right, one] at h
          subst t
          simpa [allRows, stepBirth, ready, right, next] using frame_before (ir one) (allRows l)
      · cases one : step runtime p next l () with
        | none =>
          dsimp [next] at one
          simp [step, ready, right, one] at h
        | some pair =>
          obtain ⟨l',⟨⟩⟩ := pair
          dsimp [next] at one
          simp [step, ready, right, one] at h
          subst t
          simpa [allRows, stepBirth, ready, right, next] using frame_after (il one) (allRows r)

/-- Allocation events in chronological order on a successful replay. -/
def history (p : Image Op Cut) (s : Machine State Cut) : List (Turn Bool) → List Identity
  | [] => []
  | turn :: tail =>
    match step runtime p turn s () with
    | none => []
    | some (next, _) => stepBirth p turn s ++ history p next tail

theorem run_births {s t : Machine State Cut} {p : Image Op Cut} {schedule : List (Turn Bool)}
    (h : run runtime p s () schedule = some (t,())) :
    (born (allRows t)).Perm (born (allRows s) ++ history p s schedule) := by
  induction schedule generalizing s with
  | nil =>
    simp [run] at h
    subst t
    simp [history]
  | cons e es ih =>
    cases first : step runtime p e s () with
    | none => simp [run, first] at h
    | some pair =>
      obtain ⟨u,⟨⟩⟩ := pair
      simp [run, first] at h
      simpa only [history, first, List.append_assoc] using
        (ih h).trans ((step_births first).append_right (history p u es))

/-- Starting from empty banks, the final counters enumerate precisely the
    independently observed successful allocations. -/
theorem initial_history {p : Image Op Cut} {schedule : List (Turn Bool)}
    (h : run runtime p (.active f 0 (initial n)) () schedule = some (t,())) :
    (born (allRows t)).Perm (history p (.active f 0 (initial n)) schedule) := by
  simpa [allRows] using run_births h

namespace HistoryExample

private def source : Program Ctx Op Cut :=
  let one : Ctx := [.vacant]
  let two := one ++ one
  [⟨two, (two, two), [(two, .fork 1 1 1 1 1), (two, .ret true)]⟩,
   ⟨one, (one, one), [(one, .prim (.allocate 0 (.lit 1)) 1 0), ([.owner], .prim (.release 0) 2 2),
    (one, .prim (.allocate 0 (.lit 1)) 3 2), ([.owner], .prim (.release 0) 4 4), (one, .ret true)]⟩]

example : check rules source = true := by decide
private def image := erase source

private def turn (left : Bool) (ok := true) : Turn Bool := {path := [left], env := ok}
private def turns : List (Turn Bool) :=
  [turn true, turn false false, turn false, turn true, turn false, turn true, turn true,
   turn false, turn true, turn false, turn true, turn false, turn true, turn true]
private def start : Machine State Cut := .active 0 0 (initial 2)

/-- The right worker first receives an allocation refusal. It retries before the
    left worker runs. Each worker reuses its bank after releasing its first owner. -/
example : history image start turns = [(1,0),(0,0),(0,1),(1,1)] ∧
    (run runtime image start () turns).bind (fun (s, _) =>
      s.result?.map fun (_, x) => x.flatMap Row.terminalIds) =
        some [(0,1),(0,0),(1,1),(1,0)] := by decide

end HistoryExample

end Vive.System
