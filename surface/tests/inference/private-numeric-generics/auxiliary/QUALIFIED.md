# Closed scalar auxiliary parameters

The development compiler admits explicitly closed Bool/domain parameters beside
one numeric binder T. Only T positions and the result share a fresh per-call
constraint. Closed parameters retain their own exact types. For example:

```vive
choose[T](condition:Bool,a:T,b:T)->T {
  if condition { return a; }
  return b;
}
```

The [frozen contract](CONTRACT.md), [literal cases](CASES.json) and
[historical adoption](ADOPTION.json) precede implementation. An unused ordinary
helper must infer Bool through the closed condition slot without a typed caller.
Unknown closed names refuse S_TYPE; a closed non-scalar Result refuses
S_UNSUPPORTED. Mixed numeric nominals and wrong auxiliary domains refuse S_TYPE.
Unmarked inference stays monomorphic. Zero-argument and result-only templates,
purity, access exclusions, budgets, instance identity and the Core ABI remain.

At implementation `45a7fc26f79e34d4e54a24b43fee9229e38d66a4`, all five tools
build with exit zero in 71.522403 seconds; 53 focused methods pass with exit zero
in 2.174 unittest seconds. The older tools2512 baseline deliberately rejects the
candidate and admits the concrete control; that receipt is preserved separately.

At `757f1c83f4bddf6f9063e864c66cf215a2a77f26`, tools45a7, the
[runtime receiver](runtime.py) passes 164 commands, 32 Reference and 64 native
observations over eight independent histories, two treatments, inline/shared
and GCC O0/O2. Seven histories succeed and one traps; repeated native observations
contain 56 successes and eight failures. Bool input false is a successful choice,
not an execution failure. Actual arity-one/two prototypes, full words, false
sentinel and adjacent canaries are checked. All32ELFs are retired and absent:
502848 logical/524288 allocated bytes.

The full Surface regression at that same source/tool pin passes 2917 methods
with actual and supervisor exit zero: 376.483 unittest/379.483433 supervised
seconds, unchanged HEAD. Raw ResourceWarnings remain in the receipt. No Cargo
target was created. This is not a benchmark or a new native theorem.

The separate [package gate](package/PLAN.json) at
`3474adcc9f3f949879eee2b9e6bd411c3f43a81a`, tools45a7, passes13expected commands:
12zero and one required S_TYPE refusal. Nine Reference observations repeat the
eight original cases plus restored19. A private Count-to-Byte auxiliary header
change refuses while public declaration bytes stay unchanged; exact restoration
admits again. One owned cache retires505232logical/507904allocated bytes.
This later package gate is outside the earlier full/runtime pin.

[Verified release evidence and restore inventory](../../../../../docs/research/results/private-template-auxiliaries-linux-20261117.json)
retain the baseline, build, focused tests, full regression, runtime and separately
pinned package receipts, including all exact frozen inputs and adoption history.
Paired draft275 publication is pending. No public generic ABI, non-scalar generic
permission, performance, binary-size, whole-agent token or compiler-proof claim
follows from this bounded extension.

The later [native/archive qualification](native-package/QUALIFIED.md) separately
checks two concrete exports and four reused histories in Source/cold/reused
artifact contexts. It does not extend the earlier full-suite pin.
