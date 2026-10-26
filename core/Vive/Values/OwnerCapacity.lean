import Vive.Values.OwnerReturns

namespace Vive.Values.OwnerCapacity
open Reference

abbrev Facts := List Nat

/-- A readable owner in this slot holds at least the tracked word count. -/
def Holds (cap slot : Nat) (s : Slots) := ∀ n h, readArg s (.reg cap) = .ok n →
  OwnerHeaders.header s slot = some h → n.toNat ≤ h.2

theorem Holds.extent (holds : Holds cap i s) (read : readArg s (.reg cap) = .ok n) :
    n.toNat ≤ Range.extent s i := by
  rw [OwnerHeaders.header_extent]
  cases seen : OwnerHeaders.header s i with
  | none => exact Nat.le_of_lt (UInt64.toNat_lt n)
  | some h => exact holds n h read seen

def Valid (cap : Nat) (slots : Facts) (s : Slots) := ∀ i ∈ slots, Holds cap i s

def join (a b : Facts) : Facts := a.filter b.contains

private theorem join_right (valid : Valid cap b s) : Valid cap (join a b) s := by
  intro i member
  exact valid i (List.contains_iff_mem.mp (List.mem_filter.mp member).2)

private theorem transported (old : Holds cap src s)
    (sameCap : readArg t (.reg cap) = readArg s (.reg cap))
    (sameOwner : ∀ h, OwnerHeaders.header t dst = some h → OwnerHeaders.header s src = some h) :
    Holds cap dst t := fun n h read seen => old n h (sameCap ▸ read) (sameOwner h seen)

private theorem read_eq (same : t[i]? = s[i]?) : readArg t (.reg i) = readArg s (.reg i) := by
  simp [readArg,liveAt,same]

private theorem header_eq (same : t[i]? = s[i]?) : OwnerHeaders.header t i = OwnerHeaders.header s i := by
  simp [OwnerHeaders.header,liveAt,same]

private def measured (cap : Nat) : Arg → Bool
  | .reg i => i == cap
  | .lit _ => false

private def alloc (cap d : Nat) (amount : Arg) (ok : Bool) (fs : Facts) : Facts :=
  if d == cap then [] else
    let rest := fs.filter (· != d)
    if ok && measured cap amount then d :: rest else rest

private def move (cap a b : Nat) (fs : Facts) : Facts :=
  if a == cap || b == cap then [] else
    let rest := fs.filter fun i => i != a && i != b
    if fs.contains a then b :: rest else rest

private def unaffected (p : Checked) (name : String) (args : List Nat) (i : Nat) :=
  !args.contains i || (p.procs.find? (·.decl.name == name)).any fun callee =>
    args.zipIdx.all fun (a,j) => a != i || OwnerHeaders.fixed callee j

private def returning (p : Checked) (cap : Nat) (name : String) (args fs : List Nat) : Facts :=
  if args.contains cap then [] else fs.filter (unaffected p name args)

private def ordinary (cap : Nat) (ok : Bool) (op : Op) (fs : Facts) : Facts :=
  match Range.writtenSlots ok op, OwnerHeaders.written ok op with
  | some words,some headers => if words.contains cap then [] else fs.filter fun i => !headers.contains i
  | _,_ => []

def apply (p : Checked) (cap : Nat) (ok : Bool) (fs : Facts) (op : Op) : Facts :=
  match op with
  | .alloc d amount => alloc cap d amount ok fs
  | .move a b => move cap a b fs
  | .len d src => if d == cap && src != cap then [src] else ordinary cap ok op fs
  | .call name _ args [] => returning p cap name args fs
  | .call _ _ _ (_ :: _) => []
  | _ => ordinary cap ok op fs

private theorem ordinary_sound (valid : Valid cap fs s) (raw : runOp policy s m op = .ok out) :
    Valid cap (ordinary cap out.ok op fs) out.slots := by
  intro i member
  unfold ordinary at member
  split at member <;> try contradiction
  rename_i words headers hw hh
  split at member <;> try contradiction
  rename_i outside
  obtain ⟨old,safe⟩ := List.mem_filter.mp member
  have capOther : cap ∉ words := by simpa [List.contains_iff_mem] using outside
  have ownerOther : i ∉ headers := by simpa [List.contains_iff_mem] using safe
  have same := OwnerHeaders.reference_writes raw hh i ownerOther
  exact transported (valid _ old) (read_eq (Range.reference_writes raw hw cap capOther))
    (fun _ => same ▸ id)

private theorem move_sound (valid : Valid cap fs s) (raw : runOp policy s m (.move a b) = .ok out) :
    Valid cap (move cap a b fs) out.slots := by
  intro i member
  unfold move at member
  split at member <;> try contradiction
  rename_i disjoint
  have apart : a ≠ cap ∧ b ≠ cap := by simpa using disjoint
  have capOther : cap ∉ [a,b] := by simp [Ne.symm apart.1,Ne.symm apart.2]
  have same := Range.reference_writes raw (changed := [a,b]) rfl
  have stayed := read_eq (same cap capOther)
  have kept (h : i ∈ fs.filter fun j => j != a && j != b) : Holds cap i out.slots := by
    obtain ⟨old,free⟩ := List.mem_filter.mp h
    have hdr := header_eq (same i (by simpa using free))
    exact transported (valid _ old) stayed (fun _ => hdr ▸ id)
  split at member
  · rcases List.mem_cons.mp member with rfl | rest
    · exact transported (valid a (List.contains_iff_mem.mp ‹fs.contains a = true›)) stayed
        (fun _ => OwnerHeaders.moved_header raw)
    · exact kept rest
  · exact kept member

private theorem alloc_other (raw : runOp policy s m (.alloc d amount) = .ok out) (iOther : i ≠ d) :
    out.slots[i]? = s[i]? := by
  obtain ⟨_,_,fail | success⟩ := Reference.alloc_frame raw
  · rw [fail.2]
  · obtain ⟨_,_,changed⟩ := success
    rw [changed]
    simp [Array.set!_eq_setIfInBounds,Ne.symm iOther]

private theorem alloc_sound (valid : Valid cap fs s) (raw : runOp policy s m (.alloc d amount) = .ok out) :
    Valid cap (alloc cap d amount out.ok fs) out.slots := by
  intro i member
  unfold alloc at member
  split at member <;> try contradiction
  rename_i separate
  have apart : d ≠ cap := by simpa using separate
  have sameCap := read_eq (alloc_other raw (i := cap) (Ne.symm apart))
  have kept (h : i ∈ fs.filter (· != d)) : Holds cap i out.slots := by
    obtain ⟨old,other⟩ := List.mem_filter.mp h
    have same := header_eq (alloc_other raw (i := i) (by simpa using other))
    exact transported (valid _ old) sameCap (fun _ => same ▸ id)
  split at member
  · rename_i earned
    rcases List.mem_cons.mp member with rfl | rest
    · intro n h read header
      obtain ⟨ok,measuredArg⟩ := Bool.and_eq_true_iff.mp earned
      have source : amount = .reg cap := by
        cases amount with
        | lit => contradiction
        | reg j => exact congrArg Arg.reg (by simpa [measured] using measuredArg)
      cases source
      obtain ⟨w,seen,fail | success⟩ := Reference.alloc_frame raw
      · have impossible := ok.symm.trans fail.1
        contradiction
      · obtain ⟨_,id,stored⟩ := success
        rw [sameCap,seen] at read
        cases Except.ok.inj read
        rw [stored] at header
        rw [OwnerHeaders.allocation_size header,Array.size_replicate]
        exact Nat.le_refl _
    · exact kept rest
  · exact kept member

/-- Reading the length of independently supplied storage establishes its capacity.
    The observed word can wrap when a mathematical length exceeds UInt64.max. -/
private theorem length_sound (raw : runOp policy s m (.len cap src) = .ok out) (apart : src ≠ cap) :
    Holds cap src out.slots := by
  obtain ⟨size,measured,done⟩ := bind_ok raw
  cases done
  intro n h read seen
  have stayed := header_eq (Range.set_other (s := s) cap (some (.word size.toUInt64)) src (by simpa using apart))
  have old := stayed.symm.trans seen
  have bound := Range.measured_le measured
  rw [OwnerHeaders.header_extent,old] at bound
  have cell := Range.set_word_le (s := s) cap size.toUInt64
  simpa only [Range.word,read,Except.toOption,Option.getD_some] using
    (Nat.le_trans cell (by simpa using bound) : _ ≤ h.2)

private theorem op_sound (valid : Valid cap fs s) (raw : runOp policy s m op = .ok out) :
    Valid cap (apply p cap out.ok fs op) out.slots := by
  cases op <;> try exact ordinary_sound valid raw
  case alloc => exact alloc_sound valid raw
  case move => exact move_sound valid raw
  case len d src =>
    simp only [apply]
    split
    next eligible =>
      have slots : d = cap ∧ src ≠ cap := by simpa using eligible
      rw [slots.1] at raw
      intro i member
      obtain rfl : i = src := by simpa using member
      exact length_sound raw slots.2
    next => exact ordinary_sound valid raw
  case call => contradiction


private theorem returning_sound (valid : Valid cap fs s)
    (found : p.procs.find? (·.decl.name == name) = some callee)
    (body : History p policy callee (entrySlots callee (args.map (fun i => s[i]!)).toArray) pc returned) :
    Valid cap (returning p cap name args fs) (restoreArgs (moveArgs s args) args returned) := by
  intro i member
  unfold returning at member
  split at member <;> try contradiction
  rename_i outside
  have capOther : cap ∉ args := by simpa [List.contains_iff_mem] using outside
  obtain ⟨old,safe⟩ := List.mem_filter.mp member
  have hdr : OwnerHeaders.header (restoreArgs (moveArgs s args) args returned) i = OwnerHeaders.header s i := by
    simp only [unaffected,found,Option.any_some,Bool.or_eq_true_iff] at safe
    rcases safe with notPassed | each
    · have other : i ∉ args := by simpa [List.contains_iff_mem] using notPassed
      exact header_eq (Range.call_other s returned args i other)
    · apply OwnerHeaders.on_return body
      intro j atArg
      simpa using List.all_eq_true.mp each (i,j) atArg
  exact transported (valid i old) (read_eq (Range.call_other _ _ _ _ capOther)) (fun _ => hdr ▸ id)

private inductive Step (p : Checked) (policy : RunPolicy) (proc : CheckedProc) :
    Nat → Slots → Nat → Slots → Prop where
  | jump (atPC : proc.code[pc]? = some (.jump dst)) : Step p policy proc pc s dst s
  | op (atPC : proc.code[pc]? = some (.step op yes no)) (raw : runOp policy s m op = .ok out) :
      Step p policy proc pc s (if out.ok then yes else no) out.slots
  | call (atPC : proc.code[pc]? = some (.step (.call name types args) yes no))
      (found : p.procs.find? (·.decl.name == name) = some callee)
      (body : History p policy callee (entrySlots callee (args.map (fun i => s[i]!)).toArray) ret returned)
      (ok : Bool) : Step p policy proc pc s (if ok then yes else no) (restoreArgs (moveArgs s args) args returned)

  | windowRefused (atPC : proc.code[pc]? = some (.step (.call name types args (w :: ws)) yes no)) :
      Step p policy proc pc s no s
  | windowCall (atPC : proc.code[pc]? = some (.step (.call name types args (w :: ws)) yes no)) (ok : Bool)
      (returned : Slots) : Step p policy proc pc s (if ok then yes else no) (restoreArgs (moveArgs s args) args returned)

private theorem return_step (atPC : proc.code[pc]? = some (.step (.call name types args windows) yes no))
    (prepared : prepareCall s args windows = .ok (some (values,parents)))
    (found : p.procs.find? (·.decl.name == name) = some callee)
    (body : History p policy callee (entrySlots callee values) ret returned) (ok : Bool) :
    Step p policy proc pc s (if ok then yes else no)
      (restoreArgs (moveArgs s args) args (restoreParents parents returned)) := by
  cases windows with
  | nil =>
    rw [prepare_empty] at prepared
    cases prepared
    exact .call atPC found body ok
  | cons w ws => exact .windowCall atPC ok _

private theorem on_step (h : History p policy proc start pc s) : Optimize.Visit (Step p policy proc) start pc s := by
  induction h with
  | entry => exact .entry
  | jump _ atPC prior => exact .next prior (.jump atPC)
  | op _ atPC raw prior => exact .next prior (.op atPC raw)
  | windowRefused _ atPC _ prior => exact .next prior (.windowRefused atPC)
  | call _ atPC prepared found body _ prior _ => exact .next prior (return_step atPC prepared found body _)

def edges (p : Checked) (proc : CheckedProc) (cap pc : Nat) (fs : Facts) : List (Nat × Facts) :=
  match proc.code[pc]? with
  | some (.jump dst) => [(dst,fs)]
  | some (.step op yes no) => [(yes,apply p cap true fs op),(no,apply p cap false fs op)]
  | _ => []

def solve (p : Checked) (proc : CheckedProc) (cap : Nat) :=
  Optimize.forward proc.code.size [] join (edges p proc cap)

structure Certificate (p : Checked) (proc : CheckedProc) (cap : Nat) where
  table : Array (Option Facts)
  closed : solve p proc cap = some table

def Certificate.admits (c : Certificate p proc cap) (pc i : Nat) :=
  (c.table[pc]?).join.any fun fs => fs.contains i

theorem Certificate.reference_bound (c : Certificate p proc cap)
    (trace : History p policy proc start pc s) (hit : c.admits pc i = true) : Holds cap i s := by
  have initial : Valid cap [] start := by simp [Valid]
  obtain ⟨fs,seen,valid⟩ := Optimize.facts_on_visit c.closed initial
    (fun h fit => beq_iff_eq.mp h ▸ join_right fit) (fun fit step => by
      cases step with
      | jump atPC => exact ⟨_,by simp [edges,atPC],fit⟩
      | @op _ _ _ out _ _ atPC raw =>
        exact ⟨_,by cases out.ok <;> simp [edges,atPC],op_sound (p := p) fit raw⟩
      | call atPC found body ok =>
        exact ⟨_,by cases ok <;> simp [edges,atPC,apply],returning_sound fit found body⟩
      | windowRefused atPC => exact ⟨[],by simp [edges,atPC,apply],by simp [Valid]⟩
      | windowCall atPC ok _ => exact ⟨[],by cases ok <;> simp [edges,atPC,apply],by simp [Valid]⟩)
    (on_step trace)
  change (c.table[pc]?).join = some fs at seen
  change (c.table[pc]?).join.any (fun fs => fs.contains i) = true at hit
  rw [seen] at hit
  exact valid i (List.contains_iff_mem.mp hit)

end Vive.Values.OwnerCapacity
