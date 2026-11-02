# Historical mixed-endian cursor experiments

The four original timing cohorts were rebuilt on an x86-64 Xeon. Every child ran its output check. The direct page driver checks the committed byte prefix and guards, PAM checks every decoded pixel, and the fixed MP3 stream checks 882,432 PCM bytes and all 383 hybrid calls for both source SDKs.

| Receiver | Timed children in full replay | Warm default wall time |
| --- | ---: | ---: |
| `core-page-cursor-products` | 2,048 | 0.845 s |
| `core-page-cursor-source-forms` | 1,440 | 0.433 s |
| `core-page-cursor-c-mechanisms` | 1,536 | 0.773 s |
| `core-page-cursor-media` | 1,296 | 0.876 s |
| `core-page-cursor-issuer-cost` | 84 | 5.671 s |

The first four rows reproduce 6,320 original timed children. The compiler row counts complete exports under Callgrind. It includes the original parent/broad and parent/final ABBA cohorts and a separate pre/post cohort. The warm default selects the shortest original source export and counts one parent/final pair. Cold setup builds Lean 4.19 compiler products once.

Clang and GCC passed all 3,540 machine histories and 480 adversarial histories. The tests observed 2,466 and 404 changes before refusal, respectively. The private cursor oracle passed 1,080 histories, including 73 faults after a completed lap. Its 542 zero-offset cases also checked the public wrapper.

The public source bootstrap reproduced all 15 page-declaration C units and 21 compiler-probe C units from the retained issuers. Ten captured parent/broad page units, six manual C interventions, eleven MP3 exports, the generated tables and the registered E72 VCR1 row also matched the original captures byte for byte.

| Compiler root | Broad/parent Ir | Final/parent Ir | Post/pre Ir |
| --- | ---: | ---: | ---: |
| mp3_reorder | 1.0018× | 1.0003× | 1.2738× |
| vcr1_row | 1.0006× | 1.0006× | 1.4292× |
| pam_decode | 1.0017× | 1.0003× | 1.5208× |
| sha1_update | 1.0003× | 1.0004× | 1.2128× |
| docid_v5 | 1.0003× | 1.0003× | 1.2561× |
| rest_mutation_reply | 1.0004× | 1.0004× | 1.4043× |
| block_sha256 | 1.0005× | 1.0005× | 1.2126× |

The broad lowering changed the emitted PAM decoder and MP3 reorder C. The final selection restored both, and all eleven fixed decoder C exports matched the parent. In the media cohort, complete-child CPU ratios for broad/parent ranged from 0.996× to 1.012× across the four MP3 jobs. PAM frame CPU ratios ranged from 0.992× to 1.015×. The report preserves each cell’s CPU, elapsed time and marked hybrid time separately.

The compiler costs can be compared with [issue #89](https://github.com/vive-code-lang/vive/issues/89). The [native attribution](core-page-cursor-attribution.md) measures the generated page workers behind one admission wrapper. The [study guide](../../../../studies/core/page_cursors/HISTORY.md) lists the fast selectors, artifact controls and full reproductions.
