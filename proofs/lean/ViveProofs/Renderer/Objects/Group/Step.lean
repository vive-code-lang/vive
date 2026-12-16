-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.ElementCheckProof
import ViveProofs.Renderer.Objects.Group.Calls
import ViveProofs.Renderer.Objects.Group.Unwind
import ViveProofs.Renderer.Objects.Group.Access
import ViveProofs.Renderer.Objects.Group.Division
import ViveProofs.Renderer.Objects.Member
import Vive.Core.Native.ObjectC.Arrays.Transfer
import ViveProofs.Renderer.Objects.Locals.Progress
import ViveProofs.Renderer.Objects.Progress

namespace ViveProofs.Renderer.Objects.Group
open Vive Core Reference Native ObjectC.Group
open C.Objects.Group (step)
open C.Objects.Machine (Block)
variable {p : Checked} {u : C.TranslationUnit} {im : Image p root sym u}
variable (typed : Core.Typing.WellTyped p root notes)

include typed in
private theorem primitive (cur : Current im notes policy base m f init pc s c ls) (st : Stack im notes policy base m f init ks ls)
    (free : retains im.all f pc (.step op y n)) (allowed : Views.atom op)
    (pos : f.proc.code[pc]? = some (.step op y n)) {b : Block}
    (matching : ∀ out, runOp policy s m op = .ok out → ObjectC.Machine.Follows (im.context f) base m c
      (ObjectC.Machine.writesSlot op) out (C.label y) (C.label n) (b.eval (im.context f).vars c m.regions base)) :
    ∃ next, Machine.advance p policy ⟨f.proc,pc,s⟩ ks m = .ok next ∧ Together im notes policy base next
      (C.Objects.Group.update f.worker ls ((b.eval f.worker.worker.vars c m.regions base).getD .undefined)) := by
  obtain ⟨out,ran,next⟩ := Views.activeStep (m := m) allowed typed (dispatch im) cur.typed pos
  obtain ⟨vals,read,kept,valid,changes⟩ := matching _ ran
  have label : (if out.ok then C.label y else C.label n) = C.label (if out.ok then y else n) := by split <;> rfl
  rw [label] at read
  let parent : Current im notes policy base out.mem f init (if out.ok then y else n) out.slots vals ls :=
    ⟨cur.member,next,.op cur.history pos ran,kept,
      ObjectC.Group.carry (cur.frozen.update changes free.1.1 (ObjectC.Locals.retained _) (ObjectC.Locals.silent rfl)) (free.1.2 out.ok) (cur.held.2.change changes),
      ObjectC.Partition.carry cur.fields free.2 ran changes⟩
  simp only [Image.context,Member.scope,ObjectC.Machine.scope] at read
  simp only [read,Option.getD_some,C.Objects.Group.update]
  exact ⟨_,Reference.Library.advance_step pos ran,.active parent (st.after (@valid))⟩

include typed in
private theorem divided (cur : Current im notes policy base m f init pc s c ls) (st : Stack im notes policy base m f init ks ls)
    {words : ScalarC.Workers.Bounds f.proc} (form : Divides words pc (im.context f) q r a b y n frag) (pos : f.proc.code[pc]? = some (.step (.divmod q r a b) y n))
    (keep : retains im.all f pc (.step (.divmod q r a b) y n)) (left : freeAt f pc (some q)) (right : freeAt f pc (some r)) :
    ∃ next, Machine.advance p policy ⟨f.proc,pc,s⟩ ks m = .ok next ∧ Together im notes policy base next
      (C.Objects.Group.update f.worker ls ((C.Objects.Machine.fragment f.worker.worker.vars c m.regions frag).getD .undefined)) := by
  have allowed : Locals.Ordinary (.divmod q r a b) := ⟨rfl,fun _ _ => trivial,fun _ _ _ => trivial⟩
  obtain ⟨out,ran,next⟩ := Locals.active (m:=m) allowed typed cur.typed pos im
  obtain ⟨vs,mem,run,held,mid,first,second⟩ := division (words.get.upper_on_visit cur.history.toRaw) cur.store form ran
  have pins := (cur.frozen.update first left.1 (fun _ h => h) (ObjectC.Locals.silent rfl)).update second right.1
    (ObjectC.Locals.retained _ (op := .divmod q r a b) (ok := out.ok)) (ObjectC.Locals.silent rfl)
  have pins := ObjectC.Group.carry pins (keep.1.2 out.ok) ((cur.held.2.change first).change second)
  have ready := ObjectC.Partition.carryWith (t:=vs) cur.fields keep.2 ran (by
    intro row whose _
    rw [ObjectC.Partition.kept second (by simpa [whose] using right.2),
      ObjectC.Partition.kept first (by simpa [whose] using left.2)])
  have parent : Current im notes policy base m f init (if out.ok then y else n) out.slots vs ls :=
    ⟨cur.member,next,.op cur.history pos ran,held,pins,ready⟩
  have step_ := Reference.Library.advance_step (p := p) (stack := ks) pos ran
  rw [mem] at step_
  simp only [Image.context,Member.scope,ObjectC.Machine.scope] at run
  simp only [run,Option.getD_some,C.Objects.Group.update]
  exact ⟨_,step_,.active parent st⟩

private theorem indexed {b : C.Objects.Locals.Block}
    (cur : Current im notes policy base m f init pc s c ls) (st : Stack im notes policy base m f init ks ls)
    (pos : f.proc.code[pc]? = some (.step op y n)) (ran : runOp policy s m op = .ok out) (mem : out.mem = m)
    (next : Typed.Active p root notes policy f.proc init (if out.ok then y else n) out.slots)
    (read : b.eval (im.context f).vars c (ls.map C.Objects.Group.Saved.slots) base m.regions =
        some ⟨if out.ok then C.label y else C.label n,vals,m.regions⟩)
    (kept : ObjectC.Machine.Match (im.context f) base m out.slots vals)
    (pass : Held (provided f.anchors ls) f.anchors (if out.ok then y else n) (im.context f) vals (ls.map C.Objects.Group.Saved.slots))
    (part : ObjectC.Partition.Ready (im.context f) (ObjectC.Partition.phase f.aliases (if out.ok then y else n)) out.slots vals) :
    ∃ next, Machine.advance p policy ⟨f.proc,pc,s⟩ ks m = .ok next ∧ Together im notes policy base next
      (((b.eval f.worker.worker.vars c (ls.map C.Objects.Group.Saved.slots) base m.regions).map
        (C.Objects.Group.Next.go f.worker · ls)).getD .undefined) := by
  let parent : Current im notes policy base m f init (if out.ok then y else n) out.slots vals ls :=
    ⟨cur.member,next,.op cur.history pos ran,kept,pass,part⟩
  have label : (if out.ok then C.label y else C.label n) = C.label (if out.ok then y else n) := by split <;> rfl
  rw [label] at read
  simp only [Image.context,Member.scope,ObjectC.Machine.scope] at read
  simp only [read,Option.map_some',Option.getD_some]
  have step_ := Reference.Library.advance_step (p := p) (stack := ks) pos ran
  rw [mem] at step_
  exact ⟨_,step_,.active parent st⟩

private theorem narrowPart (rule : ObjectC.Partition.Rule ctx ph pc pins op y stmt) (sub : small ⊆ pins) :
    ObjectC.Partition.Rule ctx ph pc small op y stmt := by
  have free {w} (h : ObjectC.Locals.free pins w) : ObjectC.Locals.free small w := fun i k => h i (sub k)
  have words {m} (h : ObjectC.Partition.words ctx ph pc y pins m) : ObjectC.Partition.words ctx ph pc y small m :=
    ⟨h.1,h.2.1,fun i changed hit => h.2.2.1 i changed (sub hit),h.2.2.2⟩
  induction rule with
  | project r n d h k => exact .project r n d (free h) k
  | store h => exact .store (words h)
  | load h => exact .load (words h)
  | unpack r h n k => exact .unpack r h n k
  | pack r h n k => exact .pack r h n k
  | read r h a b c => exact .read r h a (free b) c
  | flag r a b c d e => exact .flag r a b c (fun h => d (sub h)) e
  | word _ ih => exact .word (ih @words)

include typed in
theorem progress (cur : Current im notes policy base m f init pc s c ls) (st : Stack im notes policy base m f init ks ls) :
    ∃ next, Machine.advance p policy ⟨f.proc,pc,s⟩ ks m = .ok next ∧
      Together im notes policy base next (step (C.Objects.Machine.parse u) base f.worker ⟨C.label pc,c,m.regions⟩ ls) := by
  obtain ⟨_,_,ins,pos,_,_,_⟩ := Typed.site typed cur.typed.position.reached
  obtain ⟨stmt,found,rule⟩ := located cur st pos
  simp only [step,found,C.Objects.Group.perform,id_eq]
  cases rule with
  | divides form next first second => exact divided typed cur st form pos next first second
  | single plan pass free =>
    exact primitive typed cur st free (supported pass) pos (fun _ ran => access cur st plan pass ran)
  | fault signed => exact fault st signed pos
  | call child known edge safe =>
    obtain ⟨next,_,go,entered,act⟩ := call typed edge pos safe known cur st
    refine ⟨next,go,?_⟩
    simpa only [entered,Option.getD_some] using act
  | cell elem dst idx test inp pin keep =>
    obtain ⟨out,ran,next⟩ := Locals.active (m := m) (by exact ⟨rfl,fun _ _ => trivial,fun _ _ _ => trivial⟩) typed cur.typed pos im
    have permitted := test.imp_right fun hit => ElementCheck.selected cur.history.toRaw hit.2 pos ran
    obtain ⟨vals,mem,read,kept,signal,edit⟩ := ObjectC.Partition.cell permitted cur.store (cur.held.select inp.1) cur.fields selected elem dst idx ran
    have known := cur.held.2.assign (pin.2 out.ok) (inp.2 out.ok)
      (fun _ diff _ => ObjectC.Partition.kept edit diff) signal
    have signal := widenSignal signal
    have pass := cur.frozen.update edit pin.1 (ObjectC.Locals.retained _) signal
    exact indexed cur st pos ran mem next read kept (ObjectC.Group.advance pass (pin.2 out.ok) signal known)
      (ObjectC.Partition.carry cur.fields keep ran edit)
  | test row slot hit read wide site form flow =>
    obtain ⟨out,ran,next⟩ := Locals.active (m := m) (by exact ⟨rfl,fun _ _ => trivial,fun _ _ _ => trivial⟩) typed cur.typed pos im
    obtain ⟨mem,same,did⟩ := Objects.Member.test cur.store (hit ▸ cur.fields) read wide site form ran
    refine indexed cur st pos ran mem next did (same.symm ▸ cur.store) ?_ (ObjectC.Partition.carry cur.fields flow.2 ran (ObjectC.Machine.Change.same (origin := none)))
    exact ObjectC.Group.carry (cur.frozen.extend (ObjectC.Locals.retained _)) (flow.1.2 out.ok) cur.held.2
  | @numeric d _ _ op _ _ _ row slot hit site action =>
    have ordinary : Locals.Ordinary op := by
      cases action with
      | integer => exact ⟨rfl,fun _ _ => trivial,fun _ _ _ => trivial⟩
      | word form => cases form <;> exact ⟨rfl,fun _ _ => trivial,fun _ _ _ => trivial⟩
    have available (form : ScalarC.Workers.Formula) (eq : op = form.source d) :=
      Views.Group.formulaReadable typed cur.typed form (eq ▸ pos)
    obtain ⟨out,ran,next⟩ := Locals.active (m := m) ordinary typed cur.typed pos im
    rcases site with ⟨rfl,dest,keep⟩ | ⟨src,flow⟩
    · obtain ⟨mem,vals,stored,pending,pins,read⟩ := Objects.Member.transfer cur.store (hit ▸ cur.fields)
        cur.frozen dest cur.history available action ran
      have known : Known f.anchors pc vals := by
        apply Known.checked (ctx := im.context f) (parent := provided f.anchors ls) (outer := ls.map C.Objects.Group.Saved.slots)
        intro i live
        have select := cur.held.select (arg := some i) (fun _ => live)
        obtain ⟨write,rep,yes,no,guard,member⟩ := dest
        obtain ⟨_,_,_,_,valid,run⟩ := Objects.Member.transfer cur.store (hit ▸ cur.fields) select
          ⟨write,rep,yes,no,fun h => guard (input_sub h),member⟩
          cur.history available action ran
        cases read.symm.trans run
        exact valid
      exact indexed cur st pos ran mem next read stored (ObjectC.Group.carry pins (keep out.ok) known) pending
    · obtain ⟨mem,vals,stored,edit,read⟩ := Objects.Member.convert cur.store (hit ▸ cur.fields) src cur.history available action ran
      refine indexed cur st pos ran mem next read stored ?_ (ObjectC.Partition.carry cur.fields flow.2 ran edit)
      apply ObjectC.Group.carry (keep := flow.1.2 out.ok) (known := cur.held.2.change edit)
      exact cur.frozen.update edit flow.1.1 (ObjectC.Locals.retained _) (ObjectC.Locals.silent rfl)
  | @field op y stmt n form keep =>
    obtain ⟨out,ran,next⟩ := Locals.active (m := m) (Locals.editing form) typed cur.typed pos im
    obtain ⟨yes,mem,vals,stored,pending,pins,did⟩ := ObjectC.Partition.transfer (resolve := C.Objects.Machine.parse u)
      (code := f.worker) (ks := ls) form cur.store cur.fields cur.frozen ran
    have known : Known f.anchors pc vals := by
      apply Known.checked (ctx := im.context f) (parent := provided f.anchors ls) (outer := ls.map C.Objects.Group.Saved.slots)
      intro i live
      have select := cur.held.select (arg := some i) (fun _ => live)
      obtain ⟨_,_,_,_,_,valid,run⟩ := ObjectC.Partition.transfer (resolve := C.Objects.Machine.parse u)
        (code := f.worker) (ks := ls) (narrowPart form input_sub) cur.store cur.fields select ran
      cases did.symm.trans run
      exact valid
    have hist : Reference.History p policy f.proc init (if out.ok then y else n) out.slots := .op cur.history pos ran
    have advance := Reference.Library.advance_step (p := p) (stack := ks) pos ran
    simp only [yes,↓reduceIte] at next hist advance
    rw [mem] at advance
    let state : Current im notes policy base m f init y out.slots vals ls :=
      ⟨cur.member,next,hist,stored,ObjectC.Group.carry pins keep known,pending⟩
    simp only [C.Objects.Group.perform,id_eq] at did
    rw [did]
    exact ⟨_,advance,.active state st⟩
  | @access op y n b inp h flow =>
    obtain ⟨out,ran,next⟩ := Locals.active (m := m) (Locals.ordinary h) typed cur.typed pos im
    obtain ⟨vals,mem,read,kept,signal,edit⟩ := ObjectC.Locals.transfer cur.store (cur.held.select inp.1) h selected ran
    have known := cur.held.2.assign (flow.1.2 out.ok) (inp.2 out.ok)
      (fun _ diff _ => ObjectC.Partition.kept edit diff) signal
    have signal := widenSignal signal
    have pass := cur.frozen.update edit flow.1.1 (ObjectC.Locals.retained _) signal
    exact indexed cur st pos ran mem next read kept (ObjectC.Group.advance pass (flow.1.2 out.ok) signal known)
      (ObjectC.Partition.carry cur.fields flow.2 ran edit)
  | @array op y n t inp flow extra test h =>
    obtain ⟨out,ran,next⟩ := Locals.active (m := m) (Locals.array h) typed cur.typed pos im
    have safe := fun un => borrowed cur.history pos ran next (test un)
    obtain ⟨vals,mem,read,kept,pass,signal,edit⟩ := ObjectC.Arrays.transfer cur.store cur.frozen h inp.1 flow.1.1 extra.1 ran safe
    have known : Known f.anchors (if out.ok then y else n) vals := by
      obtain ⟨_,_,run,_,_,made,_⟩ := ObjectC.Arrays.transfer cur.store (cur.held.select inp.1) h selected
        (fun i k => flow.1.1 i (input_sub k)) (fun i k => extra.1 i (input_sub k)) ran safe
      cases read.symm.trans run
      exact cur.held.2.assign (flow.1.2 out.ok) (inp.2 out.ok) edit made
    refine indexed (b := .sequence t) cur st pos ran mem next read kept (ObjectC.Group.advance pass (flow.1.2 out.ok) signal known)
      (ObjectC.Partition.carryWith cur.fields flow.2 ran ?_)
    intro row whose same
    exact edit row.owner same.2 (by simpa [whose] using extra.2)
  | atom free h =>
    cases ins with
    | fault => exact (Objects.noFault h).elim
    | ret flag =>
      rw [Objects.ret h]
      exact returned typed cur st pos
    | jump loc =>
      rw [Objects.jump h]
      let parent : Current im notes policy base m f init loc s c ls :=
        ⟨cur.member,cur.typed.jump typed (dispatch im) pos,.jump cur.history pos,cur.store,ObjectC.Group.carry cur.frozen free.1 cur.held.2,
          by rw [show ObjectC.Partition.phase f.aliases loc = _ from free.2]; exact cur.fields⟩
      refine ⟨_,?_,.active parent st⟩
      simp [Machine.advance,pos,pure,Except.pure]
    | step op y n =>
      exact primitive typed cur st free (Objects.allowed h) pos
        (fun _ ran => Objects.transfer cur.store cur.history typed cur.typed pos h ran)

end ViveProofs.Renderer.Objects.Group
