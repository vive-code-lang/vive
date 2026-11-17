# Effectful arguments to a pure numeric template

The [four independent histories](CONTRACT.md) use an existing checked scalar
stamp provider and its unchanged native trace actor. The template body remains
pure; only ordinary Source argument helpers call the provider. The manually
written concrete helper has identical caller expressions and public contracts.

At `11500373115789d29c7cb66699f8dc74cfb268d5`, tools
`2512ebb27234f0275d9a13f6ee4121093a6e0f4b`, packet
`63582e3a95eeab6101193e15c8ad0eec960f6889`, the [receiver](runtime.py) passes all
135 expected statuses: 134 zero and one required missing-foreign-grant refusal.
Twelve entry/mode cells use separate Reference and native Core graphs. Sixteen
Reference observations qualify publication and held-resource zero only; its
pure stub does not observe native events. Thirty-two native observations check
complete trace, publication, raw sentinel and two canaries in both call modes
and GCC O0/O2.

The native histories observe:

| History | Publication | Complete tags |
| --- | --- | --- |
| One call | true, 33 | 10, 20 |
| Two authored calls | true, 33 | 10, 20, 10, 20 |
| Later argument traps before marking | false, unchanged sentinel | 10 |
| Later argument marks then traps | false, unchanged sentinel | 10, 20 |

Every trace has overflow false. Earlier effects remain; argument evaluation is
not memoized. The last row does not establish entry into the pure helper. The
real native export requires the existing provider's declaring-module grant.
Provider declarations match before/after. No writer actor is linked.

All 24 owned executables are removed and absent: 382752 logical/393216 allocated
bytes. [Verified release evidence and restore inventory](../../../../../docs/research/results/private-template-effectful-actuals-linux-20261117.json)
retain the plan, report, Core/C, exact tapes and unchanged provider/actor inputs.
The isolated saved reader checks Reference publication and native event scopes
separately without rerunning targets. No implementation, purity policy, Core instruction or ABI changed.
Callback refusal/malformed values, resource lifecycle, performance, native proof,
whole-agent gains and a fresh full regression are outside this finite gate.
