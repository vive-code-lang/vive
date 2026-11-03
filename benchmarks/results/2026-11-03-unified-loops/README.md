# Unified Core loop optimizer

The first integrated compiler, `44509ba67`, was compared with the pre-loop compiler on 39 native workloads and 13 compiler inputs. Its checkpoint separates Core compile latency, downstream object generation and native execution on Apple M5 Max and Intel Xeon Platinum 8573C. It includes all four native arms, the safe Rust comparison, the historical planner ledger and the independent correctness runs. [Two-host checkpoint](checkpoint-44509ba67.md)
