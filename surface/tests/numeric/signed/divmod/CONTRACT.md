# Checked signed division and remainder

Independent scratch followup after414 at3255c1246. Root owns implementation,
specs and integration. Four files freeze15 small manual histories and2 static
refusals before production edits. No target/compiler run, build, tracked edit,
Git/index/HEAD action or external research occurred.

S0 already requires truncation towardzero and r=a-trunc(a/b)*b, with remainder
sign following the dividend. The proposal is consistent: MIN/-1 selects a
quotient outside signed i64 and traps; MIN%-1 selects mathematical0 and succeeds.
An unused internal quotient is not a Source value. This intentionally differs
from the root numeric control's historical both-trap contract; retain that
control and its receipts, not silently rewrite them as this Surface policy.

Source arithmetic remains checked in its selected nominal domain at every
intermediate. Negative[-9,-2] permits contextual literal2 so -7/2=-3 succeeds;
-7%-3 selects-1 outside that interval and traps. Evaluate left then right once,
retaining their own work/guards. Dynamic-left /0 and %0 trap; both-constant zero
divisors refuse S_CONSTANT. Do not replace signed constant folding with Python
// or %, whose rounding/remainder conventions differ when signs differ.

CASES freezes every ±7/±3 quotient/remainder sign combination, both dynamic
literal-zero traps, MIN/1, distinct MIN/-1 selected results and two negative-only
nominal controls. Mathematical values and uint64 words are separately authored
literals. Exact large decimal strings and existing CLI domain decoding remain;
raw Core/build observations stay physical words. Pointer false preserves987654321;
value-root false payload is0. No C int64 ABI or native signed division is selected.

Core std/signed_divmod.vive was reviewed read-only. It uses sar sign masks,
unsigned magnitudes, Core divmod and signed encoding. Its stated MIN/-1 quotient
wraps to MIN with remainder0. Source must not blindly expose that wrapped quotient:
add overflow rejection only when the selected operator is quotient. Remainder
must not receive that unused quotient's carrier/nominal guard.

For inline magnitudes, use fresh vacant q/r outputs required by Core divmod.
On success copy the selected magnitude to ordinary scratch, then clear both q/r
before any Source overflow/domain guard can enter a common trap continuation.
Do not leave the unselected output live or guard it as a Source nominal value.
Encode the selected quotient with sign(a) xor sign(b), or remainder with sign(a),
using word operations. MIN magnitude2^63 is representable as an unsigned internal
word. Restore the selected Source guard only after this physical bookkeeping.
This is a reviewed lowering obligation, not a theorem or an executed Core product.

Pure-scalar signed whole-program fences remain; records/outcomes/resources/views/
hosts/providers/counts, signed bitwise/shifts and new defaults remain excluded.
No ABI/Core instruction change, performance or whole-agent claim follows.

Suggested eventual Conventional fixture subject:
`test(surface): freeze checked signed divmod histories`.
