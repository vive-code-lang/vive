import Vive.Core.CallFrameProof
import Vive.Core.VacantSuffix

namespace Vive.Core.VacantSuffix
open Reference

/-- If the frame contains a readable table at the recorded slot, its whole
    suffix is addressable and vacant. A missing slot cannot produce a normal
    put outcome in the raw machine. -/
def Holds : Option Fact → Slots → Prop
  | none, _ => True
  | some f, s => ∀ count cells, readIndexed s f.table = .ok (count, cells) →
      ∀ i, f.first ≤ i → i < f.limit → cells[i]? = some none

private theorem written_read {store : Slots} {count seen : Nat} {cells observed : Array (Option Value)}
    (h : readIndexed (store.set! table (some (.indexed count cells))) table = .ok (seen, observed)) :
    seen = count ∧ observed = cells := by
  by_cases inside : table < store.size
  · simp [readIndexed, liveAt, Array.getElem?_setIfInBounds, inside, bind, Except.bind, pure, Except.pure] at h
    exact ⟨h.1.symm, h.2.symm⟩
  · simp [readIndexed, liveAt, Array.getElem?_setIfInBounds, inside, bind, Except.bind, pure, Except.pure] at h

private theorem initialized (raw : runOp p s m (.sinit table (.lit n)) = .ok out)
    (ok : out.ok = true) : Holds (some ⟨table, 0, n.toNat⟩) out.slots := by
  simp only [runOp, readArg, bind, Except.bind, pure, Except.pure] at raw
  split at raw <;> cases raw
  · contradiction
  · intro count cells read i _ lt
    obtain ⟨_, rfl⟩ := written_read read
    simp [Array.getElem?_replicate, lt]

private theorem literal_put (h : Holds (some f) s) (same : table = f.table)
    (lo : f.first ≤ i.toNat) (hi : i.toNat < f.limit)
    (raw : runOp p s m (.sput table (.lit i) elem) = .ok out) :
    out.ok = true ∧ Holds (some { f with first := i.toNat + 1 }) out.slots := by
  obtain ⟨⟨n,cells⟩, read, tail⟩ := Result.bind_ok raw
  subst table
  have absent := h n cells read i.toNat lo hi
  simp only [readArg, bind, Except.bind, pure, Except.pure, absent] at tail
  cases item : liveAt s elem with
  | error msg => simp [item] at tail
  | ok v =>
    simp only [item] at tail
    cases tail
    refine ⟨rfl, ?_⟩
    intro n' cells' found j lower upper
    obtain ⟨_, rfl⟩ := written_read found
    change i.toNat + 1 ≤ j at lower
    change j < f.limit at upper
    have different : i.toNat ≠ j := by omega
    simpa [Array.getElem?_setIfInBounds, different] using h n cells read j (by omega) upper

private theorem put_valid (valid : Holds old s) (raw : runOp p s m (.sput table ix elem) = .ok out)
    (hit : put? old (.sput table ix elem) = some next) :
    out.ok = true ∧ Holds (some next) out.slots := by
  cases old with
  | none => simp [put?] at hit
  | some f =>
    cases ix with
    | reg r => simp [put?] at hit
    | lit i =>
      by_cases fits : table = f.table ∧ f.first ≤ i.toNat ∧ i.toNat < f.limit
      · simp [put?, fits] at hit
        subst next
        exact literal_put valid fits.1 fits.2.1 fits.2.2 raw
      · simp [put?, fits] at hit

private theorem frame {s t : Slots} (valid : Holds f s)
    (same : ∀ i, CallFrame.keeps plan i ok op = true → t[i]? = s[i]?) :
    Holds (retain f plan ok op) t := by
  cases f with
  | none => trivial
  | some v =>
    by_cases kept : CallFrame.keeps plan v.table ok op = true
    · simp only [retain,Option.filter,kept,if_true]
      intro n cells read i low high
      have equal := same v.table kept
      have old : readIndexed s v.table = .ok (n, cells) := by
        simpa only [readIndexed, liveAt, equal] using read
      exact valid n cells old i low high
    · simp [retain,Option.filter,kept,Holds]

private theorem run_effect (valid : Holds f s) (raw : runOp p s m op = .ok out) :
    ∃ g, effect f out.ok op plan = some g ∧ Holds g out.slots := by
  have kept := frame (plan := plan) valid (fun _ h => CallFrame.primitive_frame raw h)
  cases op <;> try exact ⟨_, rfl, kept⟩
  case sinit t arg =>
    cases arg with
    | reg _ => exact ⟨_, rfl, kept⟩
    | lit n =>
      cases ok : out.ok with
      | false => exact ⟨none, rfl, trivial⟩
      | true => exact ⟨_, rfl, initialized raw ok⟩
  case sput t i src =>
    cases hit : put? f (.sput t i src) with
    | none => exact ⟨_, by simp [effect, hit], kept⟩
    | some g =>
      obtain ⟨ok, post⟩ := put_valid valid raw hit
      exact ⟨some g, by simp [effect, hit, ok], post⟩

variable {proc : CheckedProc}

private theorem step_member (pcStep : proc.code[pc]? = some (.step op yes no))
    (taken : effect f ok op plan = some after) :
    ((if ok then yes else no), after) ∈ advance proc.code plan pc f := by
  cases ok <;> simp [advance, pcStep, taken]

private theorem edge_valid (valid : Holds f before)
    (edge : CallFrame.Step plan proc policy pc before dst after) :
    ∃ g, (dst, g) ∈ advance proc.code plan pc f ∧ Holds g after := by
  cases edge with
  | jump atPC => exact ⟨f, by simp [advance, atPC], valid⟩
  | op atPC raw =>
    obtain ⟨g, transferred, good⟩ := run_effect valid raw
    exact ⟨g, step_member atPC transferred, good⟩
  | denied atPC reason =>
    rename_i op yes
    have same : ∀ i, CallFrame.keeps plan i false op = true → before[i]? = before[i]? :=
      fun _ _ => rfl
    exact ⟨_,step_member (ok := false) atPC (by cases reason <;> rfl),frame valid same⟩
  | scheduled atPC obs =>
    exact ⟨_,step_member atPC (by cases obs <;> rfl),frame valid (fun _ kept => CallFrame.scheduled_frame obs kept)⟩
  | call atPC ok same =>
    exact ⟨_,step_member (ok := ok) atPC rfl,frame valid same⟩

private theorem join_valid {old incoming : Option Fact} (merged : common old incoming == old)
    (valid : Holds incoming s) : Holds old s := by
  by_cases same : old = incoming
  · simpa only [same] using valid
  · have empty : none = old := by simpa only [common, if_neg same] using beq_iff_eq.mp merged
    rw [← empty]
    trivial

/-- If the checker omits a put's ordinary refusal, that instruction succeeds
    on every finite reference-machine prefix that reaches it. -/
theorem Certificate.onHistory (c : Certificate proc.code plan) (validated : CallFrame.validates p plan = true)
    (path : Provider.History p policy supplied proc start pc s)
    (hit : c.provesPut pc (.sput table ix elem) = true)
    (raw : runOp policy s m (.sput table ix elem) = .ok out) : out.ok = true := by
  obtain ⟨f, found, valid⟩ := Analysis.facts_on_visit (meaning := Holds)
    c.closed (by trivial) (fun merged good => join_valid merged good)
    (fun good edge => edge_valid good edge) (CallFrame.suppliedVisit validated path)
  change (c.states[pc]?).join = some f at found
  unfold Certificate.provesPut at hit
  rw [found] at hit
  cases checked : put? f (.sput table ix elem) with
  | none => simp [checked] at hit
  | some next => exact (put_valid valid raw checked).1

theorem Certificate.on_plan (c : Certificate proc.code plan) (validated : CallFrame.validates p plan = true)
    (reach : Reachable p policy root args initial proc pc s)
    (hit : c.provesPut pc (.sput table ix elem) = true)
    (raw : runOp policy s m (.sput table ix elem) = .ok out) : out.ok = true := by
  obtain ⟨_,path⟩ := reach.history
  exact c.onHistory validated (Provider.History.lift (supplied := fun _ _ _ _ => False) path) hit raw

theorem Certificate.on_prefix (c : Certificate proc.code (CallFrame.infer p))
    (reach : Reachable p policy root args initial proc pc s)
    (hit : c.provesPut pc (.sput table ix elem) = true)
    (raw : runOp policy s m (.sput table ix elem) = .ok out) : out.ok = true :=
  c.on_plan (CallFrame.inferred_valid p) reach hit raw

private theorem raw_edge (valid : Holds f before) (edge : RawStep proc policy pc before dst after) :
    ∃ g, (dst,g) ∈ advance proc.code {} pc f ∧ Holds g after := by
  cases edge with
  | jump site => exact edge_valid valid (.jump (policy := policy) site)
  | op site raw => exact edge_valid valid (.op site raw)
  | denied site reason => exact edge_valid valid (.denied (policy := policy) site reason)
  | scheduled site obs => exact edge_valid valid (.scheduled (policy := policy) site obs)
  | windowRefused site => exact edge_valid valid (.call (policy := policy) site false (fun _ _ => rfl))
  | call site ok returned =>
    apply edge_valid valid (.call (policy := policy) site ok ?_)
    intro i safe
    apply Range.call_other
    intro hit
    obtain ⟨j,here⟩ := List.mem_iff_getElem?.mp hit
    have bound := List.all_eq_true.mp safe (i,j) (List.mem_zipIdx_iff_getElem?.mpr here)
    simp at bound

/-- Without forwarding assumptions, arbitrary returns may replace
    captured arguments. Unpassed tables retain their vacant suffix. -/
theorem Certificate.onRaw (c : Certificate proc.code) (path : Analysis.Visit (RawStep proc policy) start pc s)
    (hit : c.provesPut pc (.sput table ix elem)) (raw : runOp policy s m (.sput table ix elem) = .ok out) :
    out.ok = true := by
  obtain ⟨f,found,valid⟩ := Analysis.facts_on_visit (meaning := Holds)
    c.closed (by trivial) (fun merged good => join_valid merged good) (fun good edge => raw_edge good edge) path
  change (c.states[pc]?).join = some f at found
  unfold Certificate.provesPut at hit
  rw [found] at hit
  cases checked : put? f (.sput table ix elem) with
  | none => simp [checked] at hit
  | some next => exact (put_valid valid raw checked).1

end Vive.Core.VacantSuffix
