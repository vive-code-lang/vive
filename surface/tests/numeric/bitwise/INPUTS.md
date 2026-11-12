# Independent eager bitwise inputs

The 30 manual arithmetic decisions and six separate static host/capture decisions
precede implementation and execution. The handwritten Core uses existing and,
or and xor, explicit domain checks and division refusal to model eager failure.
No Source-generated program is its authoring control. Source-only positive and
refusal controls are separate from these runtime histories.

The base pattern is 0xa5=10100101 and0x3c=00111100. Their AND is0x24=36, OR is
0xbd=189 and XOR is0x99=153. Low63 ones and the high bit are disjoint; their OR
is U, and U xor the high bit is9223372036854775807. Existing canonical decimal
strings carry unsafe-JSON integers; Core/native observers still use the existing
raw word protocol and claim no JavaScript-safe raw output format.

Small0..10 and Floor2..17 expose real selected-domain checks:8|4 and8^4 produce12
outsideSmall,17|2 produces19 outsideFloor, and2&4 produces0 belowFloor. These
fail rather than silently narrowing. Operation literalU is not a stored Small
value:10&U validly returns10, while0|U fails its selected Small result guard.

Left-associated8^4^4 must fail at intermediate12 before it could recover8.
Likewise(2&4)|2 fails at intermediate0 before it could recover2. Valid neighbors
2^4^4=2 and(6&4)|6=6 preserve their intermediate checks. Source-only controls
also contrast refused left-associated U&U&n inSmall with admitted explicit
right grouping U&(U&n); constant folding must preserve each selected result.

Numeric0&rhs and U|rhs remain eager. Their dynamic right-hand division by zero
traps. Logical true||rhs and false&&rhs instead skip it. Comparison and arithmetic
rows distinguish (a&b)==0 and(n+1)&3 from incorrect alternative groupings. The
three-bitwise-tier row4|2^3&1 must mean4|(2^(3&1))=7. The existing range spelling
is not a new value: the separate normal-profile count Source reads endpointn&3
after the contextual0.. separator. No standalone range expression is introduced.

The six host cases retain an original borrowed Row capture before inline operand
expressions. Exact field callbacks discriminate both operands once/left-to-right,
left failure skipping right, right failure after left, selected lower-bound
failure and RHS effects under absorbing constants. Two eager cases use only the
right field expression; they must not acquire a fictitious left callback. No
dynamic cohort is silently added. These are lawful original-object callbacks,
not getter purity, physical memory access or native handle-clear counts.

Bool and distinct nominal domains remain type errors; unanchored bitwise locals
choose no numeric default. Shifts/complement remain refused separately. Root
adopts the proposed diagnostic categories before implementation. Existing hex,
underscore and longest-token &&/|| spellings and relative old precedence remain.

Both Source styles and native O0/O3 are pending at this input freeze. Reuse the
prior no-bit arithmetic Core/API byte controls, keep exact JSON/ABI/count/storage
limits unchanged, and retain first failures. No native theorem, generalized
purity, full-language, performance/deployment or minimum agent-token gain follows.
