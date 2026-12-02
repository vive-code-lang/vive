# Durable compare-and-set with one or two authors

Two compiler changes raised first-submission acceptance from **one of four to four of four** when we replayed the same four Vive patches. In the fresh [KV authoring trial](../../studies/kv_authoring/README.md), the Vive pair passed the native checks in 31.70 s and the Rust pair in 30.66 s. The Vive pair's review took 14.47 s longer, accounting for most of the 15.50 s difference in total time.

## Live trials

Each cell is one independently generated solution. All eight passed within **120,000 provider tokens per condition**. Each received an independent review with no findings. Total time and tokens include the review and every repair. The seeds select trial order only. Rust used the same compiler throughout.

| Authors | Original compiler, seed 0 | Updated compiler, seed 1 |
| --- | --- | --- |
| Vive, 1 | 71.06 s to pass · 102.99 s total<br>77,772 tokens · 26,156 for review<br>1 repair (25,186 tokens) | 41.75 s to pass · 75.34 s total<br>52,275 tokens · 26,342 for review<br>0 repairs |
| Vive, 2 | 64.21 s to pass · 86.49 s total<br>101,501 tokens · 25,809 for review<br>1 repair (25,023 tokens) | 31.70 s to pass · 56.65 s total<br>76,172 tokens · 26,031 for review<br>0 repairs |
| Rust, 1 | 33.09 s to pass · 42.65 s total<br>50,782 tokens · 25,353 for review<br>0 repairs | 27.70 s to pass · 37.58 s total<br>50,363 tokens · 25,252 for review<br>0 repairs |
| Rust, 2 | 24.80 s to pass · 34.23 s total<br>74,709 tokens · 25,444 for review<br>0 repairs | 30.66 s to pass · 41.15 s total<br>74,896 tokens · 25,386 for review<br>0 repairs |

A second author cost about 24,000 more tokens in each comparison. Vive finished sooner with two authors in both runs. In the first, shorter repair and review calls account for 14.84 s of the 16.50 s saved. Rust's two-author run was faster in the first trial and slower in the second. One public task, fixed roles and a single sample per cell cannot establish a general speedup.

## Replay of identical submissions

[Restore and grade the original patches without model calls](../2026-12-02-checked-composition/README.md#saved-inputs).

Both original Vive failures were in journal code. Each live repair accounted for over 93% of the token gap versus the corresponding Rust trial. We also replayed all four *first* submissions on both compiler revisions with fresh build caches.

| Vive submission | Original compiler | Updated compiler |
| --- | --- | --- |
| Seed 0, solo | Rejected `drop(expected,actual);` as malformed `drop _frame18 _frame19` | Pass |
| Seed 0, pair | Rejected the slice length in `packet[at,values -% prefix]` as an unknown slot | Pass |
| Seed 1, solo | Pass | Pass |
| Seed 1, pair | Rejected the offset in `packet[at +% 8,values -% 8]` as an unknown slot | Pass |

The first solo author repaired the build by splitting grouped drops. Changing only that line to `drop expected,actual;` also passed. The first pair introduced a local variable for the slice length. The compiler now [lowers both cleanup spellings](https://github.com/vive-code-lang/vive/commit/bdbed2280d) and [evaluates slice coordinates in source order](https://github.com/vive-code-lang/vive/commit/e4a5859884). The new pair independently exercised the latter change. The new solo author used neither new form. Replays establish which submissions the changes recovered. They cannot predict the cost of a repair a model never made.

## Accounting and reproduction

The [per-call measurements](usage.tsv) cover 22 turns. Seed 0 used 294,637 input and 10,127 output tokens. Seed 1 used 245,378 input and 8,328 output tokens. Input includes 25,856 cached tokens in the second Rust pair. Reported input exceeded the standalone prompt count by 20,506 to 20,560 tokens per turn (tiktoken 0.13.0, `o200k_base`). The nearly constant gap suggests substantial session overhead. Token counts are independent of pricing.

```sh
./benchmarks/bench study kv-authoring -- --out /tmp/kv-trial \
  --model gpt-6.2-sol --effort medium --tokens 120000 --seed 1
```

- The seed-0 trial used the package compiler, standard library, runtime and service seeds at `43619de1821532227437ddfd2c138bff009695a2`. The study driver was staged separately and committed as `8e54567482`. The order was Rust solo, Vive solo, Vive pair, Rust pair. A pause before the pairs was outside all trial clocks.
- Seed 1 used `52c152dbff7abed617411576a107a568f307e2f3` with unchanged study and service sources. The order was Rust pair, Vive solo, Rust solo, Vive pair. Each trial used a frozen compiler executable and source snapshot. Authors received full source and common editing instructions. These runs do not measure a language-specific editor.
- Both ran on 2026-12-02 UTC on an Apple M5 Max with macOS 26.7.3, deployment target 14.0, Apple Clang 21.0.0, Rust and Cargo 1.96.0, Python 3.12.13 and Codex CLI 0.175.0-alpha.2.
- Both live drivers and all 22 model calls exited 0. In both cohorts the baselines and references passed, skipped sync caused a premature reply, and refused replay failed after SIGKILL. Cold rebuilds on the original trial toolchains reproduced all ten outcomes, including the two build rejections (exit 1). Each successful build (exit 0) passed the independent wire, crash, held-sync and I/O failure checks. Raw prompts, model replies and host logs remain private.
