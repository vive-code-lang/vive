# Function-local count owner budgets

The original test compared two identical callers holding a pair of vector owners. Each calls a helper after draining both vectors. One helper uses `while`, the other a counted loop. The experiment isolated an admission bug where a counted helper reduced the allowed number of owners in its caller. The ten runtime inputs reuse the transfer corpus. [Inputs](INPUTS.json) · [Original cases](REUSE.json) · [Recorded run and tool pins](QUALIFIED.md)

The language has since retired the numeric owner caps in that experiment. A counted body must preserve the required duties on its back edge and account for the owners at each exit. From the repository root after `./dev build`, exercise the paired programs and the current ownership rules. [Iteration rules](../../../spec/SPEC.md#s-iter-005) · [Compiler tests](../../component/test_function_count_owner_limit.py)

```sh
python3 -m unittest surface.tests.component.test_function_count_owner_limit \
  surface.tests.component.test_iteration_local_transitions
```

For the earlier limits and the explicit raw-cap refusals, use the packet and tool revisions from the recorded run. The physical observer checks trap sentinels internally and reports allocation, free and live counts. [Original study design](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/iteration/function-count-owner-limit/README.md) · [Refusal cases](FENCES.json) · [Raw-cap probe](RawCaps.lean)
