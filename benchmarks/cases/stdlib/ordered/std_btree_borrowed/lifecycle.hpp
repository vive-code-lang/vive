#pragma once
#include "bench.hpp"

namespace btree_bench {
using Word = std::uint64_t;
using Run = bool (*)(Word, Word, Word *);

struct Trace {
    std::string_view shape;
    Word scenario, empty, small, full;
};

template<std::size_t N>
bench::Sample exercise(void *symbol, const bench::Settings &settings,
                       const Trace (&traces)[N], bool rejects_duplicate_build) {
    const auto run = reinterpret_cast<Run>(symbol);
    const auto *trace = std::find_if(traces, traces + N, [&](const auto &row) {
        return row.shape == settings.shape;
    });
    bench::require(trace != traces + N, "unknown ordered collection workload");
    Word result = UINT64_MAX;
    bench::require(run(0, trace->scenario, &result) && result == trace->empty, "empty tree digest");
    bench::require(run(16, trace->scenario, &result) && result == trace->small, "small tree digest");
    bench::require(run(128, trace->scenario, &result) && result == trace->full, "timed tree digest");
    if (rejects_duplicate_build) {
        // The historical permutation masks by n-1. At n=3 it repeats a build key.
        result = UINT64_MAX;
        const Word duplicate_scenario = 2 + (trace->scenario & 1);
        bench::require(!run(3, duplicate_scenario, &result) && result == UINT64_MAX,
                       "duplicate build published a digest");
    }
    return bench::measure(settings, [&](Word) {
        run(128, trace->scenario, &result);
        return result;
    });
}
} // namespace btree_bench
