-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Header
import ViveProofs.Renderer.Floating.Primitives.Agreement

/-! A valid header preserves the bit representation on loads and
    stores. Its selected aliases identify the numerical primitives
    required by each parsed worker. -/

namespace ViveProofs.Renderer.Floating.Header
open Vive.IEEE
open Vive.C.Floating.Header

@[simp] theorem octets_length (n value : Nat) : (octets n value).length = n := by
  induction n generalizing value with
  | zero => rfl
  | succ _ ih => simp [octets, ih]

theorem number_octets (n value : Nat) (h : value < 256^n) : number (octets n value) = value := by
  induction n generalizing value with
  | zero => simp [octets, number]; omega
  | succ n ih =>
    have small : value / 256 < 256^n := by rw [Nat.pow_succ] at h; omega
    rw [octets, number, ih _ small]
    change value % 256 + 256 * (value / 256) = value
    exact Nat.mod_add_div ..

theorem copyBytes_full (bigEndian : Bool) (h : value < 256^n) : copyBytes bigEndian n n value = value := by
  have len : (arrange bigEndian (octets n value)).length ≤ n := by cases bigEndian <;> simp [arrange]
  rw [copyBytes, List.take_of_length_le len]
  cases bigEndian <;> simp [arrange, number_octets n value h]

private theorem pow_bytes (p : Precision) : 256^(bytes p) = 2^p.width := by cases p <;> decide

theorem bitcast_preserves (cast : Cast) (src dst : Kind) (ok : cast.Valid src dst) (byteOrder : Bool)
    (x : Raw src.precision) : cast.apply byteOrder src.precision x = x := by
  rcases ok with ⟨srcEq, dstEq, same, methods⟩
  have small : x.toNat < 256^(bytes src.precision) := by rw [pow_bytes]; exact x.isLt
  rcases methods with builtin | memory
  · simp [Cast.apply, srcEq, dstEq, ← same, builtin, Nat.mod_eq_of_lt x.isLt]
  · simp [Cast.apply, srcEq, dstEq, ← same, memory, Nat.mod_eq_of_lt x.isLt, copyBytes_full byteOrder small]

private theorem group_valid (ok : lib.Valid) (p : Precision) : (Library.group lib p).Valid p := by
  cases p <;> first | exact ok.1 | exact ok.2

@[simp] theorem load_preserves (ok : Library.Valid lib) (order : Bool) (p : Precision) (x : Raw p) :
    lib.load order p x = x :=
  bitcast_preserves _ _ _ (group_valid ok p).1 order x

theorem store_preserves (ok : Library.Valid lib) (order : Bool) (p : Precision) (x : Raw p) :
    (lib.group p).store.apply order p x = x :=
  bitcast_preserves _ _ _ (group_valid ok p).2 order x

open Vive.C.Floating (Invocation Worker)

theorem requested_method (lib : Library) (order : Bool) (p : Precision) (call : Invocation p) :
    (lib.request order p call).primitive p = lib.method (call.primitive p) := by
  cases call <;> rfl

theorem meaning_request (ok : Library.Valid lib) (order : Bool) (p : Precision) (call : Invocation p) :
    meaning p (lib.request order p call) = meaning p call := by
  cases call <;> simp [Library.request, meaning, load_preserves ok]

def Required (lib : Library) (w : Worker) (host : Host) :=
  ∀ p call, call.primitive p ∈ lib.required w → (meaning p call).permitted p (host p call)

theorem required_link (ok : Library.Valid lib) (order : Bool) (host : Required lib w platform) :
    Requires w (lib.link order platform) := by
  intro p call uses
  have method : (lib.request order p call).primitive p ∈ lib.required w :=
    List.mem_map.mpr ⟨_, uses, (requested_method lib order p call).symm⟩
  have result := host p _ method
  rw [meaning_request ok] at result
  rw [Library.link, store_preserves ok]
  exact result

theorem linked_canonical (ok : Library.Valid lib) (order : Bool) : lib.link order canonical = canonical := by
  funext p call
  rw [Library.link, store_preserves ok]
  cases call <;> simp [Library.request, canonical, Vive.C.Floating.ExactPlatform.canonical, load_preserves ok]

end ViveProofs.Renderer.Floating.Header
