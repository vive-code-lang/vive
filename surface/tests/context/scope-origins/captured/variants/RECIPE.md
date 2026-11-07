# Fixed installation recipes

[installation.py](installation.py) binds each of the three
[external source maps](APPROVALS.md) to its exact Git revision, path, byte length
and object before accepting an offered profile. It preserves all 43 members,
including the complete 39-member compiler closure. The other 42 member bindings,
bootstrap and historical query remain identical to the original installation.

The variant is a trusted installation choice. Worker requests cannot select a
worker, profile, approval, policy or hook. The original healthy recipe remains
unchanged. A self-consistent offered map does not provide its own authority.

The prospective capture branch validates every source object and the bootstrap
before encoding or writing its five installation files. Its manifest records
the selected variant. Root's separate [encoding selection](encoding-selection.json)
now passes three complete data encodings at `379b3e88d`, with every decoded member
checked against its external object. No captured member, worker or query ran.
Root previously derived
the three distinct [profile identities](identities.json) from the committed
recipe and exact Git objects at `556fd7e1f`. That read-only metadata selection
did not encode sources, write installations or run workers. The identities are
external receiver inputs, never request-selectable options.

Run the isolated, guarded metadata checks from the repository root:

```sh
python3 -I -B surface/tests/context/scope-origins/captured/variants/check_recipe.py \
  --root "$PWD" --output /tmp/vive-variant-recipe-normal.json
python3 -I -O -B surface/tests/context/scope-origins/captured/variants/check_recipe.py \
  --root "$PWD" --output /tmp/vive-variant-recipe-optimized.json
```

Root and the author each passed 68 controls in both modes. Positives use the
fixed original 42 rows plus independently supplied worker literals. Negatives
cover substituted workers, unknown self-consistent maps, omitted or reordered
members, type confusion, changed external approvals and altered baseline data.
All process, encoding, capture, language-import, member-execution, write and
network guards remained zero; Git reads inside the checks are closed mocks.
Capture ordering is checked from syntax, without invoking capture.

The [receiver](RECEIVER.md) and [controller](CONTROLLER.md) have passed their
bounded source/pure checks. The selected twelve paired workers and their
original/restored saved inspection now pass; [results](results/summary.json)
retain the narrower causal scope.
The original manual packet and its future null slots stay unchanged.
