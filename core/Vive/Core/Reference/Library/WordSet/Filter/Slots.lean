-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Filter.Model
import Vive.Core.Reference.Library.Adapter.Specialize

/-! Opening and closing repackage the same set. Empty sets
    start past the last bucket, regardless of retained capacity. -/
namespace Vive.Core.Reference.Library.WordSet.Filter
open Adapter
variable {K : Type} [Key K]

inductive Mark where | mask | top | free | len | dirs | bin | ptr | skip | link | idx | addr
  deriving DecidableEq
inductive Data where | cells | meta deriving DecidableEq
abbrev Part := Payload Mark Data
abbrev Slot := Symbol Mark Part
abbrev Frame := Structured Mark Data
def num (n : Mark) : Part := .word (.ref n)
def reg (n : Mark) := (num n).symbol
def owner : Part := .tuple [.atom .cells,.atom .meta,num .mask,num .top,num .free]
def token (b p : Part) : Part := .tuple [owner,b,p]
def current := token (num .bin) (num .ptr)
def probe : Part := .tuple [current,num .idx,num .addr]
def values (x : Cursor K) (s : Slots) : Env Mark Data where
  scalar
    | .mask => mask x.t.cap | .top => x.t.top.toUInt64 | .free => x.t.links vacant
    | .len => x.t.len.toUInt64 | .dirs => (dirs x.t.cap).toUInt64
    | .bin => x.bin.toUInt64 | .ptr => x.ptr | .skip => (x.bin+1).toUInt64
    | .idx => x.index.toUInt64 | .addr => x.addr | .link => encode x.index
  object
    | .cells => x.t.row.storage | .meta => x.t.dir.owner
  memory _ := x.mem
  policy := x.policy
  saved := s
def context (v : Cursor K × Slots) := values v.1 v.2
private theorem width (c : Nat) : mask c+1=(dirs c).toUInt64 := by simp [mask]
private theorem index_ (i : Nat) : encode i-1=i.toUInt64 := by simp [encode]
def reader (p : Checked) : Reader (World.structured (context (K:=K))) p where
  primitive := structured? context
  calculate op a b := match op,a,b with
    | .add,.ref .mask,.lit n => if h : n=1 then some ⟨.ref .dirs,fun _ => by subst n;exact width _⟩ else none
    | .add,.ref .bin,.lit n => if h : n=1 then some ⟨.ref .skip,fun _ => by subst n;exact (UInt64.ofNat_add ..).symm⟩ else none
    | .sub,.ref .link,.lit n => if h : n=1 then some ⟨.ref .idx,fun _ => by subst n;exact index_ _⟩ else none
    | .add,.ref .dirs,.ref .idx => some ⟨.ref .addr,fun _ => (UInt64.ofNat_add ..).symm⟩
    | _,_,_ => none

namespace Edge
def spec (init : Bool) (x : Cursor K) : Call :=
  let move := fun a b => Call.mk #[some a,none] x.mem x.policy 0 true #[none,some b] x.mem
  if init then move x.t.owner x.begin_.token else move x.token x.t.owner

private def empty (x : Cursor K) := decide (x.t.len=0)
variable (K) in
private abbrev Input := Sample (empty (K:=K))
private def select (x : Input K b) : Cursor K × Slots := (x.val,#[])
private abbrev world (K : Type) [Key K] (b) := World.structured (context (K:=K)) ∘ select (b:=b)
private def pattern (init b : Bool) : Pattern Mark Part :=
  let v := if b then num .dirs else .word (.lit 0)
  let move := fun (a z : Part) => Pattern.mk #[a.symbol,.vacant] true #[.vacant,z.symbol] 0
  if init then move owner (token v v) else move current owner
private theorem meaning (init b) (x : Input K b) :
    (pattern init b).eval (world K b x)=spec init x.val := by
  cases init
  · rfl
  · have flag : decide (x.val.t.len=0)=b := x.property
    cases b
    · simp only [spec,Cursor.begin_,if_neg (of_decide_eq_false flag)];rfl
    · simp only [spec,Cursor.begin_,if_pos (of_decide_eq_true flag)];rfl
private theorem size (x : Input K b) : (x.val.t.len.toUInt64==0)=b := by
  have le := Nat.lt_of_le_of_lt x.val.valid.inside (cap_fit x.val.valid.fits)
  have eq : (x.val.t.len.toUInt64==0)=empty x.val := by
    apply Bool.eq_iff_iff.mpr
    simp [empty,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' le]
  exact eq.trans x.property

private def path (p : Checked) (b) : Reader (world K b) p :=
  let r := (reader (K:=K) p).specialize (select (b:=b))
  {r with
    primitive op f m := match op with
      | .slen j i =>
        if h : f.object? i=some (.ref (.atom .cells)) then
          some ⟨true,f.set! j (reg .len),m,fun x => by
            have row : WordDeque.Image.Holds ((world K b x).slots f) i x.val.t.row := .inr ((world K b x).held h)
            dsimp only;rw [row.length,Env.put];rfl⟩
        else none
      | op => r.primitive op f m
    compare op a v := match op,a,v with
      | .eq,.ref .len,.lit n => if h : n=0 then some ⟨b,fun x => by subst n;exact size x⟩ else none
      | _,_,_ => none}
def paths (init : Bool) (p : Checked) : Cases (spec (K:=K) init) Bool Mark Part p :=
  ⟨[false,true],by decide,empty,world K,pattern init,meaning init,path p⟩
end Edge
end Vive.Core.Reference.Library.WordSet.Filter
