# Forward a byte-library call

Re-export the original entries with a public import. To fix the start
position, declare a prefix function and pass `first` by name.

```vive
pub import "../modules/checksum.vive" as crc (whole, window)
pub fn prefix(input:bytes, last:crc.Count):crc.Reply => crc.window(.., first: 0)?
```

The caller supplies the read-only view and the exclusive end position.
`..` passes the matching parameters through to `window`. The
[component test](../../../component/test_byte_forwarding.py) checks
the [forwarding client](typed.vive) and [explicit calls](../modules/client.vive)
against the original prefix observations.

```sh
python3 -m unittest surface.tests.component.test_byte_forwarding
```

## Historical forwarding qualification

The following profile, results and commands describe the original compiler.

The [input/API/refusal packet](CASES.json) at `10f7266da` precedes implementation.
[Diagnostic review](DIAGNOSTICS.md) retains original forecasts and actual earlier
barriers. Initial harness-hook and stale-revision failures are also preserved;
no numeric answer or former refusal oracle was relaxed.

## Finite runtime result

| Subject | Reference | Native O0/O3 |
| --- | ---: | ---: |
| Explicit wrappers, CRC16+2 reused / six prefix rows | 48 | 96 |
| Static declarations, same separately labelled rows | 48 | 96 |
| Separate optimized Core prefix control | 6 | 12 |

Total102/204 observations preserve selected canonical APIs, successful zero,
ordinary refusal versus trap, physical staged output activity and unchanged bytes.
Both requested Source routes share checked frames; they are not independent
algorithms. The six prefix-entry rows are distinct from the explicit reused
CRC16+2 packet. Forty-two binaries retired727,280 logical bytes; none remain.

Runtime used captured declaration metadata and existing Core executables with
identities checked across phases. The first public-query attempt automatically
started a declaration-host build; its owned process group was cancelled and
has no survivors. A separate emitter-output-base failure preceded the corrected
runtime route. Original reports remain intact; the completed Core-prefix control
is resumed once, never counted twice. The successful route makes no refresh or
public CLI calls. This is not qualification of newer Core optimizer commits.

Eight original Source methods plus one informed no-count boundary method pass
in normal/optimized Python;16 adjacent byte methods,
48 scalar/resource forwarding/count methods and81 unit methods pass normally.
The informed control admits its old explicit no-count byte wrapper and refuses
the static declaration, preserving the bounded new profile. Both specs are D134/C145; source lock and grammar remain unchanged. [Retained runtime evidence](EVIDENCE.md) restores292 verified release members.
Separate [public-tool histories](tools/CASES.json) pass four events/nine CLI calls
at `4a2646caf`, including all three APIs, complete prefix context, static body-edit
refusals without mutation and imported-body freshness. These ran after a deliberate
Lean/C declaration-host refresh; they add no native program observations.

## Source accounting

Pinned tiktoken0.12.0 gives the same counts under cl100k_base/o200k_base:
34 tokens for all three static entries versus85 for explicit wrappers. Charging
the unchanged287-token CRC module and58-token provider gives379 versus430.
This is a local Source-versus-Source comparison. The separate one-entry Core
prefix adapter is not compared against a three-entry Source client. Complete
agent costs, teaching, repairs and fair Core whole-task gates remain open.
