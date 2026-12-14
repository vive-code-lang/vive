-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Flow
import Vive.Core.Range.Observations
import Vive.Core.RangeBounds
import Vive.Core.RangeReference
import Vive.Core.ReferenceHistory

/-! Project reference visits onto the storage, cursor and limit tracked by a
    range certificate and prove access bounds under its entry guards. -/
namespace Vive.Core.Range
open Reference

theorem join_right (valid : Valid r s) : Valid (join l r) s :=
  ⟨fun h => valid.1 (Bool.and_eq_true_iff.mp h).2,fun h => valid.2 (Bool.and_eq_true_iff.mp h).2⟩

theorem Effect.apply_sound {e : Effect} (valid : Valid f s) (permitted : e.permits s t) : Valid (e.apply f) t := by
  obtain ⟨len,idx,lim,compared,measured⟩ := permitted
  have cap : (e.apply f).cap = true → t.limit ≤ t.length := by
    intro hit
    rcases Bool.or_eq_true_iff.mp hit with read | same
    · exact measured read
    · obtain ⟨pair,sameLim⟩ := Bool.and_eq_true_iff.mp same
      obtain ⟨had,sameLen⟩ := Bool.and_eq_true_iff.mp pair
      rw [lim sameLim,len sameLen]
      exact valid.1 had
  refine ⟨cap,?_⟩
  intro hit
  rcases Bool.or_eq_true_iff.mp hit with same | test
  · obtain ⟨pair,sameIdx⟩ := Bool.and_eq_true_iff.mp same
    obtain ⟨had,sameLen⟩ := Bool.and_eq_true_iff.mp pair
    rw [idx sameIdx,len sameLen]
    exact valid.2 had
  · obtain ⟨hasCap,taken⟩ := Bool.and_eq_true_iff.mp test
    exact Nat.lt_of_lt_of_le (compared taken) (cap hasCap)

theorem Certificate.in_bounds {c : Certificate proc gated} (entry : gated = true → start.limit ≤ start.length)
    (trace : Analysis.Visit (Step (c.rule.graph proc)) start pc s)
    (admitted : c.admits pc owner idx = true) : s.index < s.length := by
  have initial : Valid ⟨gated,false⟩ start := ⟨entry,by simp⟩
  obtain ⟨f,found,valid⟩ := Analysis.FlowGraph.onVisit (meaning := Valid) c.closed initial
    join_right (fun valid permitted => Effect.apply_sound valid permitted) trace
  have hit := (Bool.and_eq_true_iff.mp admitted).2
  simp only [found,Option.any_some] at hit
  exact valid.2 hit

def project (r : Rule) (s : Slots) : State := ⟨extent s r.storage,word s r.index,word s r.limit⟩

theorem writes {r : Rule} {args : List Nat} (same : ∀ j, j ∉ args → t[j]? = s[j]?) :
    (r.writes args).permits (project r s) (project r t) := by
  refine ⟨fun h => extent_eq (same _ ?_),fun h => word_eq (same _ ?_),fun h => word_eq (same _ ?_),?_,?_⟩
  all_goals simp_all [Rule.writes,List.contains_iff_mem]

private theorem compare_permits (r : Rule) (fn : Cmp) (a b : Arg)
    (left : readArg s a = .ok l) (right : readArg s b = .ok v) :
    (r.effect (fn.eval l v) (.cmp fn a b)).permits (project r s) (project r s) := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,?_,by simp [Rule.effect,writtenSlots,Rule.writes]⟩
  intro test
  change r.comparison fn a b (fn.eval l v) = true at test
  unfold Rule.comparison at test
  split at test
  · rename_i i n hit
    obtain ⟨x,y,lo,hi,lt⟩ := strict_reads left right hit
    simp only [Bool.and_eq_true, beq_iff_eq] at test
    obtain ⟨rfl,rfl⟩ := test
    simpa only [project, seen lo, seen hi] using lt
  · contradiction

private theorem cleared : ({} : Effect).permits s t := by simp [Effect.permits]

theorem run_permits (r : Rule) (raw : runOp policy s m op = .ok out) :
    (r.effect out.ok op).permits (project r s) (project r out.slots) := by
  have ordinary : (((writtenSlots out.ok op).map r.writes).getD ({} : Effect)).permits
      (project r s) (project r out.slots) := by
    cases known : writtenSlots out.ok op with
    | none => exact cleared
    | some changed => exact writes (reference_writes raw known)
  cases op <;> try exact ordinary
  case cmp fn a b =>
    obtain ⟨same,_,_,left,right,edge⟩ := cmp_values raw
    rw [same,edge]
    exact compare_permits r fn a b left right
  case store dst idx value =>
    obtain ⟨v,stored,next⟩ := Result.bind_ok raw
    cases v <;> try contradiction
    obtain ⟨i,_,next⟩ := Result.bind_ok next
    obtain ⟨w,_,done⟩ := Result.bind_ok next
    split at done <;> cases done
    · exact ordinary
    · obtain ⟨_,idx,lim,test,len⟩ := writes (r := r) (set_other (s := s) dst _)
      exact ⟨fun _ => store_length stored _,idx,lim,test,len⟩
  case len d src =>
    obtain ⟨n,read,done⟩ := Result.bind_ok raw
    cases done
    obtain ⟨len,idx,lim,other,_⟩ := writes (r := r) (set_other (s := s) d (some (.word n.toUInt64)))
    refine ⟨len,idx,lim,other,?_⟩
    intro used
    simp only [Rule.effect,writtenSlots,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at used
    obtain ⟨⟨hd,hs⟩,ne⟩ := used
    change word _ r.limit ≤ extent _ r.storage
    rw [← hd,← hs,extent_eq (set_other (s := s) d _ src (by simpa using Ne.symm ne))]
    exact Nat.le_trans (set_word_le d _) (measured_le read)

private theorem step_edge {r : Rule} (atPC : proc.code[pc]? = some (.step op yes no))
    (permits : (r.effect ok op).permits s t) :
    Step (r.graph proc) pc s (if ok then yes else no) t := by
  refine ⟨_,?_,permits⟩
  cases ok <;> simp [Rule.graph,atPC,Rule.edges]

private theorem project_visit (r : Rule) (v : Analysis.Visit (RawStep proc policy) start pc s) :
    Analysis.Visit (Step (r.graph proc)) (project r start) pc (project r s) := by
  induction v with
  | entry => exact .entry
  | next _ edge prior =>
    apply Analysis.Visit.next prior
    cases edge with
    | jump atPC =>
      refine ⟨r.writes [],?_,writes (fun _ _ => rfl)⟩
      simp [Rule.graph,atPC,Rule.edges]
    | op atPC executed => exact step_edge atPC (run_permits r executed)
    | scheduled atPC obs =>
      apply step_edge atPC
      cases obs <;> exact cleared
    | denied atPC why =>
      apply step_edge (ok := false) atPC
      cases why <;> first | exact writes (fun _ _ => rfl) | exact cleared
    | windowRefused atPC => exact step_edge (ok := false) atPC (writes (fun _ _ => rfl))
    | call atPC ok returned =>
      apply step_edge atPC
      exact writes (call_other _ returned _)

private theorem cert_read {c : Certificate proc gated}
    (entry : gated = true → word start c.rule.limit ≤ extent start c.rule.storage)
    (trace : Analysis.Visit (RawStep proc policy) start pc s) (hit : c.admits pc owner idx = true)
    (index : readArg s idx = .ok v) : v.toNat < extent s owner := by
  have safe := c.in_bounds entry (project_visit c.rule trace) hit
  obtain ⟨o,tag⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).1
  have same := beq_iff_eq.mp o
  cases idx with
  | lit => contradiction
  | reg i =>
    have sameIndex : i = c.rule.index := beq_iff_eq.mp tag
    subst i
    change word s c.rule.index < extent s c.rule.storage at safe
    simpa only [seen index,same] using safe

def Plan.guardsHold (p : Plan proc) (s : Slots) := ∀ g ∈ p.guards, word s g.2 ≤ extent s g.1

theorem Plan.reference_bound {p : Plan proc} (gate : hot = true → p.guardsHold start)
    (trace : Analysis.Visit (RawStep proc policy) start pc s) (hit : p.admits hot pc owner idx = true)
    (index : readArg s idx = .ok v) : v.toNat < extent s owner := by
  rcases Bool.or_eq_true_iff.mp hit with known | version
  · obtain ⟨c,_,allowed⟩ := List.any_eq_true.mp known
    exact cert_read (by simp) trace allowed index
  · obtain ⟨isHot,guarded⟩ := Bool.and_eq_true_iff.mp version
    obtain ⟨c,member,allowed⟩ := List.any_eq_true.mp guarded
    apply cert_read _ trace allowed index
    intro _
    apply gate isHot (c.rule.storage,c.rule.limit)
    exact p.contains_guard member

theorem Plan.reference_load {p : Plan proc} (gate : hot = true → p.guardsHold start)
    (trace : Analysis.Visit (RawStep proc policy) start pc s) (hit : p.admits hot pc owner idx = true)
    (view : readWords s owner = .ok xs) (index : readArg s idx = .ok v) (d : Nat) :
    ∃ w, xs[v.toNat]? = some w ∧ runOp policy s m (.load d owner idx) =
      .ok ⟨true,s.set! d (some (.word w)),m⟩ := by
  have bound := p.reference_bound gate trace hit index
  rw [extent_words view] at bound
  have cell := getElem?_pos xs v.toNat bound
  exact ⟨_,cell,by simp [runOp,view,index,cell,bind,Except.bind,pure,Except.pure]⟩

theorem Plan.reference_store {p : Plan proc} {ownerId : Nat} (gate : hot = true → p.guardsHold start)
    (trace : Analysis.Visit (RawStep proc policy) start pc s) (hit : p.admits hot pc owner idx = true)
    (view : liveAt s owner = .ok (.owner ownerId cells)) (index : readArg s idx = .ok v)
    (value : readArg s a = .ok w) :
    runOp policy s m (.store owner idx a) = .ok ⟨true,s.set! owner (some (.owner ownerId (cells.set! v.toNat w))),m⟩ := by
  have bound := p.reference_bound gate trace hit index
  rw [owner_extent view] at bound
  simp [runOp,view,index,value,bound,bind,Except.bind,pure,Except.pure]

private theorem Plan.byte_fits {p : Plan proc} (gate : hot = true → p.guardsHold start)
    (trace : Analysis.Visit (RawStep proc policy) start pc s) (hit : p.admits hot pc owner idx = true)
    (view : liveAt s owner = .ok (.byteView bytes)) (index : readArg s idx = .ok v) :
    ¬ v.toNat + ByteLayout.u8.bytes > bytes.length := by
  have inside := p.reference_bound gate trace hit index
  simp [extent,OwnerHeaders.header,OwnerHeaders.tag,view,Except.toOption] at inside
  simp only [ByteLayout.bytes]
  omega

theorem Plan.reference_byte_load {p : Plan proc} (gate : hot = true → p.guardsHold start)
    (trace : Analysis.Visit (RawStep proc policy) start pc s) (hit : p.admits hot pc owner idx = true)
    (view : liveAt s owner = .ok (.byteView bytes)) (index : readArg s idx = .ok v) (dst : Nat) :
    runOp policy s m (.byteLoad dst owner idx .u8) =
      .ok ⟨true,s.set! dst (some (.word (bytes.wordAt m v.toNat .u8))),m⟩ := by
  have read : readByteView s owner = .ok bytes := by simp [readByteView,view,bind,Except.bind,pure,Except.pure]
  simp [runOp,read,index,p.byte_fits gate trace hit view index,bind,Except.bind,pure,Except.pure]

/-- Only the index test disappears. An oversized value refuses before any byte
    is written, including when a previous loop iteration already wrote to memory. -/
theorem Plan.reference_byte_store {p : Plan proc} (gate : hot = true → p.guardsHold start)
    (trace : Analysis.Visit (RawStep proc policy) start pc s) (hit : p.admits hot pc owner idx = true)
    (view : liveAt s owner = .ok (.byteView bytes)) (index : readArg s idx = .ok v)
    (value : readArg s a = .ok w) :
    runOp policy s m (.byteStore owner idx a .u8) =
      if !bytes.external || w > ByteLayout.u8.maxValue then .ok ⟨false,s,m⟩ else
        let data := m.regions[bytes.region]!.set! (bytes.start + v.toNat) w.toUInt8
        .ok ⟨true,s,{m with regions := bytes.region.set m.regions data}⟩ := by
  have read : readByteView s owner = .ok bytes := by simp [readByteView,view,bind,Except.bind,pure,Except.pure]
  by_cases ok : bytes.external
  case neg => simp [runOp,read,index,value,ok,bind,Except.bind,pure,Except.pure]
  by_cases wide : w > ByteLayout.u8.maxValue
  · simp [runOp,read,index,value,wide,ok,p.byte_fits gate trace hit view index,bind,Except.bind,pure,Except.pure]
  · simp [runOp,read,index,value,wide,ok,p.byte_fits gate trace hit view index,bind,Except.bind,pure,Except.pure]
    rfl

end Vive.Core.Range
