# Vive Surface

Surface is Vive's higher-level source language and frontend, owned by Shahzad's team. It checks and lowers its supported development profiles through Core, the lower-level language and systems layer owned by Jeff's team. The root `./vive` numeric prototype remains separate. Broader S0 and production syntax are still candidates.

## Start here

Run from the repository root:

```sh
./surface/vive check surface/spec/examples/sum.vive
./surface/vive api surface/spec/examples/sum.vive
./surface/vive run surface/spec/examples/sum.vive --entry sum_to --inputs '[20]'
./surface/vive build surface/spec/examples/sum.vive --entry sum_to --inputs '[20]' --output /tmp/vive-sum
/tmp/vive-sum
```

The example returns 210. `run` and `build` require Core's pinned `lake build vive nativeC declarations`; native builds also need a C compiler. The `run` and `build` examples bind the input during emission. For runtime inputs, callable libraries, generated headers and provider integration, use the [build and export guide](BUILDING.md). Consult the [implemented profile](spec/SPEC.md#implemented-scalar-development-profile) before using other S0 examples.

## Choose a guide

| Task | Guide |
| --- | --- |
| Find current work, qualified evidence and the next step | [Resume checkpoint](STATE.md), [machine checkpoint](PROGRESS.json), [plan](PLAN.md) |
| Look up language rules | [Surface specification](spec/SPEC.md), [HTML edition](spec/SPEC.html), [paired-spec maintenance](../docs/spec/README.md) |
| Lower, export or call native code | [Build and export](BUILDING.md), [Core interface](CORE_INTERFACE.md), [shared scalar calls](CALL_SHARING.md) |
| Make a checked source edit or retrieve context | [Checked editing](EDITING.md) |
| Run independent behavior and native integration checks | [Testing](TESTING.md) |
| Review feature and resource coverage | [Features](FEATURES.md), [resource protocols](RESOURCES.md), [syntax lessons](SYNTAX.md) |
| Understand design choices and measurements | [Decisions](DECISIONS.md), [research map](RESEARCH.md), [token efficiency](TOKENS.md) |

The token target is at least 2x efficiency against equivalent direct Core authoring while preserving guarantees and execution efficiency. The first six-task source probe missed that target; whole-agent cost remains unmeasured. See the token guide for current evidence and fair comparison rules.

Follow the repository and Surface `AGENTS.md` instructions and the [coordination protocol](../docs/agent-coordination.md) for interface changes.
