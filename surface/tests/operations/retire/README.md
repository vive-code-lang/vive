# First typed-unit receiver: consume Ready, retain its view

This is the **preimplementation fixture** for a small Surface operation path.
`candidate.vive` and `candidate-trap.vive` are proposed source inputs and are not
yet accepted by the development compiler. The existing S0 grammar permits a
resource declaration without `using`; scalar-0 currently requires a finalizer.
Admitting a duty without one needs a new bounded contract, not a fake terminal.

The proposed private function takes exactly one view and a Ready duty tied to
that view. Its external terminal consumes Ready on both declared ordinary exits
and retains the original view. It returns a closed Result. A typed compilation
unit would keep this function private; it is not a native host entry. No new
public owning ABI or raw constructor follows from this bring-up step.

The direct Core controls preserve two source origins:

1. The client module contains the private sink and a test-only ordinary forwarder
   that can call it. The forwarder takes an already-owned `Ready@slot`.
2. The provider module contains the original private issuer and the scripted
   scalar driver. It mints one Ready, calls the forwarder and observes the Result.

Core links each canonical file once, so this checked test graph can contain
mutual imports without merging the modules' private authority. Import-cycle
support here is a Core fact, not new Surface module-cycle admission. A future
Surface replay queries the original provider before appending these driver
declarations, then checks the complete final graph with Core.

The published `close_ready` body always succeeds. Its successful path and declared
refusal custody are checked, but a real refused call is not claimed. A separate
controlled provider changes that terminal's final ordinary return to `err` after
the same consumption. Both continuations must preserve distinct Result tags.
The trap variant consumes Ready first and then reports failure without publishing
either caller output; the Surface candidate must accomplish that through a real
checked domain failure. A corresponding trap before consumption must reject.

The five generations deliberately exercise the Core driver's full-word transport;
the Surface candidate never receives or manipulates that generation word. This
does not add wide Surface numeric domains or event-authentication guarantees.
The empty backing view and logical permit are not an OS read or device grant.

The next implementation must preserve the direct controls, reject missing or
double consumption, keep private issuers private and reject any modeled trap
that would lose Ready. Native comparison is a required later stage, not something
this candidate source inherits from the Core control.

Run the independent hand-Core receiver with built Core tools:

```sh
.venv/bin/python surface/tests/operations/retire/control.py \
  --lake /path/to/pinned/lake --core-tools-built-from FULL_REVISION \
  --artifacts /tmp/vive-retire-control
```

It requires 20 Reference and 80 native observations (Clang O0/O2, GCC O2 and
Clang ASan/UBSan), plus separate client/provider private-boundary rejections.
Every command, input and output is retained. Generated C, binaries and copied
fixture modules stay outside Git. This qualifies the control before Surface
implementation; it is not a generated-source success claim.

Frozen `47fc0239` passes the full control with Core tools `15193fa1`. The
[record](../../../../docs/spec/results/surface-retire-control.json) retains all
commands and observations without generated C. Earlier draft runs stay separate.
