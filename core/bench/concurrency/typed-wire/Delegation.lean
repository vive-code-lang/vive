-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Queue

/-! Successful provider operations of the two workers in `delegate_receiver.vive`.
    The courier transports the data receiver itself. Its arrival grants the
    recipient authority to use the independent data queue. -/
namespace OwnedChannel.Delegation

deriving instance DecidableEq for Action
deriving instance DecidableEq for World

inductive Role where | sender | receiver deriving DecidableEq
inductive Op where | courier (a : Action) | data (a : Action) deriving DecidableEq

structure Frame (handle word : Type) where
  sends : List Op
  receives : List Op
  courier : World handle
  data : World word
  deriving DecidableEq

private def openLane (x : α) : World α := ⟨true, true, [x], none, []⟩
private def drained (x : α) : World α := ⟨false, false, [], none, [x]⟩

def initial (h : α) (w : β) : Frame α β :=
  ⟨[.courier .send, .courier .closeSender, .data .send, .data .closeSender],
   [.courier .receive, .courier .closeReceiver, .data .receive, .data .closeReceiver],
   openLane h, openLane w⟩

def terminal (h : α) (w : β) : Frame α β := ⟨[], [], drained h, drained w⟩

private def commit (q : World α) (a : Action) : Option (World α) :=
  let result := step q a
  if result.1 then some result.2 else none

private def perform (s : Frame α β) : Op → Option (Frame α β)
  | .courier a => (commit s.courier a).map fun next => {s with courier := next}
  | .data a => (commit s.data a).map fun next => {s with data := next}

/-- One real queue step by the selected worker, advancing only its program. -/
def fire (s : Frame α β) : Role → Option (Frame α β)
  | .sender => match s.sends with
    | op :: rest => (perform s op).map fun next => {next with sends := rest}
    | [] => none
  | .receiver => match s.receives with
    | op :: rest => (perform s op).map fun next => {next with receives := rest}
    | [] => none

private def Frame.map (f : α → γ) (g : β → δ) (s : Frame α β) : Frame γ δ :=
  ⟨s.sends, s.receives, s.courier.map f, s.data.map g⟩

private theorem commit_map (f : α → β) (q : World α) (a : Action) :
    commit (q.map f) a = (commit q a).map (World.map f) := by
  unfold commit
  rw [map_step]
  cases issued : step q a with
  | mk yes next => cases yes <;> rfl

private theorem perform_map (f : α → γ) (g : β → δ) (s : Frame α β) (op : Op) :
    perform (s.map f g) op = (perform s op).map (Frame.map f g) := by
  cases op with
  | courier a =>
    simp only [perform, Frame.map, commit_map, Option.map_map]
    cases commit s.courier a <;> rfl
  | data a =>
    simp only [perform, Frame.map, commit_map, Option.map_map]
    cases commit s.data a <;> rfl

private theorem fire_map (f : α → γ) (g : β → δ) (s : Frame α β) (role : Role) :
    fire (s.map f g) role = (fire s role).map (Frame.map f g) := by
  obtain ⟨xs,ys,courier,payload⟩ := s
  cases role with
  | sender =>
    cases xs with
    | nil => rfl
    | cons op xs =>
      let source : Frame _ _ := ⟨op::xs,ys,courier,payload⟩
      change ((perform (source.map f g) op).map (fun next => {next with sends := xs})) =
        ((perform source op).map (fun next => {next with sends := xs})).map (Frame.map f g)
      rw [perform_map]
      dsimp only [source]
      cases perform ⟨op::xs,ys,courier,payload⟩ op <;> rfl
  | receiver =>
    cases ys with
    | nil => rfl
    | cons op ys =>
      let source : Frame _ _ := ⟨xs,op::ys,courier,payload⟩
      change ((perform (source.map f g) op).map (fun next => {next with receives := ys})) =
        ((perform source op).map (fun next => {next with receives := ys})).map (Frame.map f g)
      rw [perform_map]
      dsimp only [source]
      cases perform ⟨xs,op::ys,courier,payload⟩ op <;> rfl

/-- When the data receive is next in the source worker, its sole received
    courier value must be the original data receiver. -/
def HoldsGrant (h : α) (s : Frame α β) : Prop :=
  match s.receives with
  | .data .receive :: _ => s.courier.incoming = [h]
  | _ => True

private def correctGrant (s : Frame Unit Unit) : Bool :=
  match s.receives with
  | .data .receive :: _ => decide (s.courier.incoming = [()])
  | _ => true

private theorem grant_map (s : Frame Unit Unit) (h : α) (w : β)
    (valid : correctGrant s = true) : HoldsGrant h (s.map (fun _ => h) (fun _ => w)) := by
  obtain ⟨xs, ys, c, d⟩ := s
  cases ys with
  | nil => trivial
  | cons op rest =>
    cases op with
    | courier a => trivial
    | data a =>
      cases a <;> try trivial
      have incoming : c.incoming = [()] := of_decide_eq_true valid
      change (c.incoming.map (fun _ => h)) = [h]
      rw [incoming]
      rfl

/-- Every enabled choice consumes one of the remaining operations, reaches the
    exact terminal frame at zero, and has a successor while work remains. -/
def Covers (h : α) (w : β) : Nat → Frame α β → Prop
  | 0, s => s = terminal h w
  | n+1, s =>
    let l := fire s .sender
    let r := fire s .receiver
    HoldsGrant h s ∧ (l.isSome || r.isSome) = true ∧
      l.elim True (Covers h w n) ∧ r.elim True (Covers h w n)

private def check : Nat → Frame Unit Unit → Bool
  | 0, s => decide (s = terminal () ())
  | n+1, s =>
    let l := fire s .sender
    let r := fire s .receiver
    correctGrant s && (l.isSome || r.isSome) && l.all (check n) && r.all (check n)

private theorem checked (n : Nat) (s : Frame Unit Unit) (valid : check n s = true)
    (h : α) (w : β) : Covers h w n (s.map (fun _ => h) (fun _ => w)) := by
  induction n generalizing s with
  | zero =>
    have same : s = terminal () () := of_decide_eq_true valid
    subst s
    rfl
  | succ n ih =>
    simp only [check, Bool.and_eq_true] at valid
    simp only [Covers, fire_map]
    refine ⟨grant_map s h w valid.1.1.1, ?_⟩
    cases l : fire s .sender <;> cases r : fire s .receiver <;>
      simp_all [Option.elim, Option.all] <;> exact ⟨ih _ valid.1, ih _ valid.2⟩

/-- For every actual handle and data word, every possible sequence of successful
    worker steps is able to proceed and finishes after exactly eight events. -/
theorem all_orders (h : α) (w : β) : Covers h w 8 (initial h w) := by
  exact checked 8 (initial () ()) (by decide) h w

theorem Covers.enabled (ready : Covers h w (n+1) s) : ∃ role t, fire s role = some t := by
  have live := ready.2.1
  cases a : fire s .sender with
  | some t => exact ⟨.sender, t, a⟩
  | none =>
    cases b : fire s .receiver with
    | some t => exact ⟨.receiver, t, b⟩
    | none => simp [a,b] at live

theorem Covers.after (ready : Covers h w (n+1) s) (actual : fire s role = some t) : Covers h w n t := by
  cases role with
  | sender => simpa [actual, Option.elim] using ready.2.2.1
  | receiver => simpa [actual, Option.elim] using ready.2.2.2

private theorem commit_inventory (weight : α → Nat) (ran : commit q a = some next) :
    inventory weight next = inventory weight q := by
  by_cases success : (step q a).1 = true
  · have result : (step q a).2 = next := by simpa [commit, success] using ran
    exact result ▸ conserved weight q a
  · simp [commit, success] at ran

private def counts (handleWeight : α → Nat) (wordWeight : β → Nat) (s : Frame α β) :=
  (inventory handleWeight s.courier, inventory wordWeight s.data)

private theorem performed_counts (handleWeight : α → Nat) (wordWeight : β → Nat)
    (ran : perform s op = some t) : counts handleWeight wordWeight t = counts handleWeight wordWeight s := by
  cases op with
  | courier a =>
    cases result : commit s.courier a with
    | none => simp [perform, result] at ran
    | some q =>
      have update : {s with courier := q} = t := by simpa [perform, result] using ran
      subst t
      simp [counts, commit_inventory handleWeight result]
  | data a =>
    cases result : commit s.data a with
    | none => simp [perform, result] at ran
    | some q =>
      have update : {s with data := q} = t := by simpa [perform, result] using ran
      subst t
      simp [counts, commit_inventory wordWeight result]

private theorem fired_counts (handleWeight : α → Nat) (wordWeight : β → Nat)
    (ran : fire s who = some t) : counts handleWeight wordWeight t = counts handleWeight wordWeight s := by
  cases who with
  | sender =>
    cases head : s.sends with
    | nil => simp [fire, head] at ran
    | cons op rest =>
      cases result : perform s op with
      | none => simp [fire, head, result] at ran
      | some next =>
        have update : {next with sends := rest} = t := by simpa [fire, head, result] using ran
        subst t
        exact performed_counts (t := next) handleWeight wordWeight result
  | receiver =>
    cases head : s.receives with
    | nil => simp [fire, head] at ran
    | cons op rest =>
      cases result : perform s op with
      | none => simp [fire, head, result] at ran
      | some next =>
        have update : {next with receives := rest} = t := by simpa [fire, head, result] using ran
        subst t
        exact performed_counts (t := next) handleWeight wordWeight result

def replay (s : Frame α β) : List Role → Option (Frame α β)
  | [] => some s
  | actor :: rest => (fire s actor).bind fun next => replay next rest

private theorem replay_counts (handleWeight : α → Nat) (wordWeight : β → Nat)
    (ran : replay s actors = some t) : counts handleWeight wordWeight t = counts handleWeight wordWeight s := by
  induction actors generalizing s with
  | nil => cases ran; rfl
  | cons actor rest ih =>
    cases first : fire s actor with
    | none => simp [replay, first] at ran
    | some next =>
      have tail : replay next rest = some t := by simpa [replay, first] using ran
      exact (ih tail).trans (fired_counts handleWeight wordWeight first)

/-- Every committed prefix conserves both original values. Choosing the
    indicator of any identity counts it across the sender, both queues and
    the receiver, including while the grant is in flight. -/
theorem custody (handleWeight : α → Nat) (wordWeight : β → Nat)
    (ran : replay (initial h w) actors = some t) :
    inventory handleWeight t.courier = handleWeight h ∧ inventory wordWeight t.data = wordWeight w := by
  simpa [counts, initial, openLane, inventory] using replay_counts handleWeight wordWeight ran


/-- The all-orders fact applies after an arbitrary successful replay. -/
theorem Covers.reachable (ready : Covers h w n s) (ran : replay s actors = some t) :
    Covers h w (n - actors.length) t := by
  induction actors generalizing n s with
  | nil =>
    cases ran
    simpa using ready
  | cons actor rest ih =>
    cases first : fire s actor with
    | none => simp [replay, first] at ran
    | some next =>
      have tail : replay next rest = some t := by simpa [replay, first] using ran
      cases n with
      | zero =>
        change s = terminal h w at ready
        subst s
        cases actor <;> simp [fire, terminal] at first
      | succ n =>
        simpa using ih (Covers.after ready first) tail

/-- At every reachable data read the recipient has exactly the original
    receiver. This follows from its source program and the capacity-one
    provider transitions, without an extra guard on the data operation. -/
theorem original_grant (history : replay (initial h w) actors = some s)
    (head : s.receives = .data .receive :: rest) : s.courier.incoming = [h] := by
  have reached := (all_orders h w).reachable history
  generalize count : 8 - actors.length = n at reached
  cases n with
  | zero =>
    change s = terminal h w at reached
    subst s
    simp [terminal] at head
  | succ n => simpa [HoldsGrant, head] using reached.1

end OwnedChannel.Delegation
