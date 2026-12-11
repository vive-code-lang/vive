import Vive.Analysis.Flow
import Vive.Core.OwnerCapacity.Plan
import Vive.Core.OwnerReturns
import Vive.Core.Reference.Provider.History

namespace Vive.Core.OwnerCapacity
open Reference Transfer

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

private theorem transported (old : Holds cap src s)
    (sameCap : readArg t (.reg cap) = readArg s (.reg cap))
    (sameOwner : ∀ h, OwnerHeaders.header t dst = some h → OwnerHeaders.header s src = some h) :
    Holds cap dst t := fun n h read seen => old n h (sameCap ▸ read) (sameOwner h seen)

private theorem ordinary_eq (cap : Nat) (ok : Bool) (op : Op) (fs : Facts) :
    ordinary cap ok op fs =
      match Range.writtenSlots ok op, OwnerHeaders.written ok op with
      | some words,some headers => if words.contains cap then [] else fs.filter fun i => !headers.contains i
      | _,_ => [] := by
  unfold ordinary
  split
  · rename_i empty
    cases List.isEmpty_iff.mp empty
    split <;> simp
  · rfl

private theorem ordinary_sound (valid : Valid cap fs s) (raw : runOp policy s m op = .ok out) :
    Valid cap (ordinary cap out.ok op fs) out.slots := by
  intro i member
  rw [ordinary_eq] at member
  split at member <;> try contradiction
  rename_i words headers hw hh
  split at member <;> try contradiction
  rename_i outside
  obtain ⟨old,safe⟩ := List.mem_filter.mp member
  have capOther : cap ∉ words := by simpa [List.contains_iff_mem] using outside
  have ownerOther : i ∉ headers := by simpa [List.contains_iff_mem] using safe
  have same := OwnerHeaders.reference_writes raw hh i ownerOther
  exact transported (valid _ old) (readArg_reg_congr (Range.reference_writes raw hw cap capOther))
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
  have stayed := readArg_reg_congr (same cap capOther)
  have kept (h : i ∈ fs.filter fun j => j != a && j != b) : Holds cap i out.slots := by
    obtain ⟨old,free⟩ := List.mem_filter.mp h
    have hdr := OwnerHeaders.header_congr (same i (by simpa using free))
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
  have sameCap := readArg_reg_congr (alloc_other raw (i := cap) (Ne.symm apart))
  have kept (h : i ∈ fs.filter (· != d)) : Holds cap i out.slots := by
    obtain ⟨old,other⟩ := List.mem_filter.mp h
    have same := OwnerHeaders.header_congr (alloc_other raw (i := i) (by simpa using other))
    exact transported (valid _ old) sameCap (fun _ => same ▸ id)
  split at member
  · rename_i earned
    rcases List.mem_cons.mp member with rfl | rest
    · intro n h read header
      obtain ⟨ok,measuredArg⟩ := Bool.and_eq_true_iff.mp earned
      have source : amount = .reg cap := by
        cases amount with
        | lit => contradiction
        | reg j => exact congrArg IR.Arg.reg (by simpa [measured] using measuredArg)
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
  obtain ⟨size,measured,done⟩ := Result.bind_ok raw
  cases done
  intro n h read seen
  have stayed := OwnerHeaders.header_congr (Range.set_other (s := s) cap (some (.word size.toUInt64)) src (by simpa using apart))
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
    (body : (∃ pc, Analysis.Visit (RawStep callee policy)
      (entrySlots callee (args.map (fun i => s[i]!)).toArray) pc returned) ∨ callee.decl.nativeLeaf.isSome) :
    Valid cap (returning p cap name args fs) (restoreArgs (moveArgs s args) args returned) := by
  intro i member
  simp only [returning,Checked.findProc?_eq,found,Option.any_some] at member
  split at member <;> try contradiction
  rename_i outside
  have capOther : cap ∉ args := by simp at outside; exact outside.2
  have sameCap := readArg_reg_congr (Range.call_other s returned args cap capOther)
  split at member
  · rename_i eligible
    obtain ⟨all,only⟩ := Bool.and_eq_true_iff.mp eligible
    by_cases passed : i ∈ args
    · rcases body with ⟨_,path⟩ | native
      · intro n h read seen
        obtain ⟨src,old,held⟩ := OwnerHeaders.moved_origin only passed path seen
        exact valid src (List.contains_iff_mem.mp (List.all_eq_true.mp all src old)) n h (sameCap ▸ read) held
      · simp_all [OwnerHeaders.onlyMoves]
    have hdr := OwnerHeaders.header_congr (Range.call_other s returned args i passed)
    exact transported (valid i member) sameCap (fun _ => hdr ▸ id)
  obtain ⟨old,safe⟩ := List.mem_filter.mp member
  have hdr : OwnerHeaders.header (restoreArgs (moveArgs s args) args returned) i = OwnerHeaders.header s i := by
    simp only [unaffected,Option.any_some,Bool.or_eq_true_iff] at safe
    rcases safe with notPassed | each
    · have other : i ∉ args := by simpa [List.contains_iff_mem] using notPassed
      exact OwnerHeaders.header_congr (Range.call_other s returned args i other)
    · obtain ⟨local_,all⟩ := Bool.and_eq_true_iff.mp each
      rcases body with ⟨_,path⟩ | native
      · apply OwnerHeaders.on_raw_return path
        intro j atArg
        simpa using List.all_eq_true.mp all (i,j) atArg
      · have nothing := (Bool.and_eq_true_iff.mp local_).1
        simp_all
  exact transported (valid i old) sameCap (fun _ => hdr ▸ id)

private def Step (p : Checked) (proc : CheckedProc) (cap pc : Nat) (s : Slots) (dst : Nat) (t : Slots) :=
  ∀ fs, Valid cap fs s → ∃ out, (dst,out) ∈ edges p proc cap pc fs ∧ Valid cap out t

private theorem edges_eq (p : Checked) (proc : CheckedProc) (cap pc : Nat) (fs : Facts) :
    edges p proc cap pc fs =
      (proc.code[pc]?).elim [] fun ins => ins.mapEdges fs fun ok op => apply p cap ok fs op := by
  unfold edges
  cases proc.code[pc]? with
  | none => rfl
  | some i =>
    simp only [Option.elim_some]
    split <;> rfl

private theorem return_step (atPC : proc.code[pc]? = some (.step (.call name types args windows) yes no))
    (prepared : prepareCall s args windows = .ok (some (values,parents)))
    (found : p.procs.find? (·.decl.name == name) = some callee)
    (body : (∃ pc, Analysis.Visit (RawStep callee policy) (entrySlots callee values) pc returned) ∨
      callee.decl.nativeLeaf.isSome) (ok : Bool) :
    Step p proc cap pc s (if ok then yes else no)
      (restoreArgs (moveArgs s args) args (restoreParents parents returned)) := by
  intro fs fit
  cases windows with
  | nil =>
    rw [prepare_empty] at prepared
    cases prepared
    exact ⟨_,by cases ok <;> simp [edges_eq,atPC,apply],returning_sound fit found body⟩
  | cons _ _ => exact ⟨[],by cases ok <;> simp [edges_eq,atPC,apply],by simp [Valid]⟩

private theorem denied (why : MayDeny op) (fit : Valid cap fs s) :
    Valid cap (apply p cap false fs op) s := by
  intro i h
  apply fit
  cases why <;> simp [apply,alloc,ordinary_eq,Range.writtenSlots,OwnerHeaders.written] at h
  all_goals exact h.2.1

private theorem step_mem {ok : Bool} (site : proc.code[pc]? = some (.step op yes no)) :
    ((if ok then yes else no),apply p cap ok fs op) ∈ edges p proc cap pc fs := by
  cases ok <;> simp [edges_eq,site]

private theorem on_step (h : Provider.History p policy supplied proc start pc s) :
    Analysis.Visit (Step p proc cap) start pc s := by
  induction h with
  | entry => exact .entry
  | jump _ site prior => exact .next prior (fun _ fit => ⟨_,by simp [edges_eq,site],fit⟩)
  | op _ site raw prior =>
    apply Analysis.Visit.next prior
    intro _ fit
    exact ⟨_,step_mem site,op_sound (p := p) fit raw⟩
  | denied _ site eligible prior =>
    exact .next prior (fun _ fit => ⟨_,by simp [edges_eq,site],denied (p := p) (Provider.mayDeny eligible) fit⟩)
  | scheduled _ site obs prior =>
    apply Analysis.Visit.next prior
    intro fs _
    refine ⟨_,step_mem site,?_⟩
    cases obs <;> simp [Valid,apply,ordinary_eq,Range.writtenSlots]
  | windowRefused _ site _ prior => exact .next prior (fun _ _ => ⟨[],by simp [edges_eq,site,apply],by simp [Valid]⟩)
  | call _ site prepared found body _ prior _ =>
    exact .next prior (return_step site prepared found (.inl ⟨_,body.toRaw⟩) _)
  | native _ site prepared found leaf _ prior =>
    exact .next prior (return_step (policy := policy) site prepared found (.inr (by simp [leaf])) _)

theorem Certificate.provider_bound (c : Certificate p proc cap)
    (trace : Provider.History p policy supplied proc start pc s) (hit : c.admits pc i = true) : Holds cap i s := by
  have initial : Valid cap [] start := by simp [Valid]
  obtain ⟨fs,seen,valid⟩ := Analysis.facts_on_visit c.closed initial
    Analysis.FactRules.joined (fun fit step => step _ fit) (on_step trace)
  change (c.table[pc]?).join = some fs at seen
  change (c.table[pc]?).join.any (fun fs => fs.contains i) = true at hit
  rw [seen] at hit
  exact valid i (List.contains_iff_mem.mp hit)

theorem Certificate.reference_bound (c : Certificate p proc cap)
    (trace : History p policy proc start pc s) (hit : c.admits pc i = true) : Holds cap i s :=
  c.provider_bound (Provider.History.lift (supplied := fun _ _ _ _ => False) trace) hit

end Vive.Core.OwnerCapacity
