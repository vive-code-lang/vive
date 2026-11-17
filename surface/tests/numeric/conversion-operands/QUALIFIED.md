# Existing numeric operand forms

At `0cd70609bb21b63b17d524da5f82ad0b69aac058`, tools
`8a2ed37a653d1fe75983225554a6a7635797a984` pass all49 commands,18Reference
observations and36native observations over nine independently frozen inputs.
Both inline/shared Core and GCC O0/O2 execute the same literal expectations.

For i:Count0..2, `17+Byte(i)` and `Byte(17)+Byte(i)` publish17/18/19.
`Byte(17+i)` checks Count arithmetic first and traps at each input. This qualifies
existing nominal/intermediate-guard behavior; it adds no conversion, inference,
static rejection or generic rule. The delivered phase correction is unchanged.

Actual native prototypes, complete output words, false MAX-1 sentinel and two
canaries are checked. Four owned ELFs were retired:62368logical/65536allocated
bytes; all are absent. The [frozen contract](CONTRACT.md) remains a forecast;
this guide records its actual result. [Verified receipts and restoration](../../../../docs/research/results/conversion-operands-linux-20261117.json)
retain exact commands, bytes and tool identities. No full-suite, effect-order,
high-byte/full-word/signed-policy, native theorem or agent-token gain follows.
