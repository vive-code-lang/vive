# Complete Surface operation clients

The original accountants charge for the entry, adapters and shared handling code needed to execute a client. On the `cl100k_base` tokenizer the direct lexical client used 1,239 tokens in selector form and 1,307 with explicit exits, against 1,368 for its fixed-zero Core client. The staged client used 1,112 tokens, including its Core glue, against 1,071 for the original Core client. [Both tokenizers and every original field](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/surface/lexical-source-accounts.json.gz)

| Client form | Surface source | Account program | Complete Core / Surface cl100k tokens |
| --- | --- | --- | --- |
| Wrapped lexical selector and explicit exits | `044be89f1` | `fd1d5d22c` | 1,448 / 1,357 / 1,425 |
| Direct lexical selector and explicit exits | `4f507b850` | `12dfb701c` | 1,368 / 1,239 / 1,307 |
| Three staged units and their glue | `3ac27ee90` | `337b9aeea` | 1,071 / 1,112 |

The study expands the original finite run records at their public Git revisions. It uses the real provider declarations to regenerate the checked units and entries at each Surface revision, then runs that edition’s accountant. The matched fields include each authored file, provider, reference/native observer, selected declaration exchange, resolved client contract, generated Core and the separate tokenizer counts for actual imports and adapters.

```sh
./benchmarks/bench study surface-lexical-source-accounts --tokenizer-env /path/to/venv
./benchmarks/bench study surface-lexical-source-accounts --original --tokenizer-env /path/to/venv
```

With tiktoken 0.12.0 and its BPE data available, the bounded Xeon command took 2.89 seconds and the complete three-edition command took 8.43 seconds. Both used isolated Python. [Source preparation and original accounting](../../studies/surface/operation_accounts/run.py)
