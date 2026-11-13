# Opt-in standalone size build

Select build --opt s, mapping to -Os. Existing default2 and explicit0/2 keep
their exact commands and semantics. Linux size builds compile generated C and
runtime.c with function/data sections and link --gc-sections; Darwin selects
-dead_strip instead of ELF linker flags. Defer -Oz, LTO, stripping, static linking,
unwind/exception changes and new backends. Unsupported compiler/linker options
must fail clearly without silently downgrading or replacing a prior output.

This builds the existing scalar, input-specialized Core-observation executable.
It does not make Bytes/provider/outcome entries CLI-buildable or change the raw
Core JSON/ABI. Callable CRC size/constant-table studies are separate. The newer
Core source gates speed plans on optimization without __OPTIMIZE_SIZE__; do not
claim its table behavior from old cached tools or these scalar-only fixtures.

Freeze semantic cases, flags and publication expectations before code. Run both
existing modes as controls and size candidate against the same inputs. Preserve
traps/output behavior, executable permissions, actual complete artifact bytes
and actual tool identities. A flag-dispatch test may mock sys.platform for
Linux/Darwin; that is not physical Darwin execution. Record dynamic dependencies
separately. No universal size/speed or application/deployment/token claim.

Keep changes in CLI/native driver and relevant docs/tests; no compiler-language
or Core change/default policy is selected. Atomic publication retains both bytes
and executable permissions of an existing target on compiler/linker failure.
Clean only owned inactive binaries after measurements/consumers finish.
