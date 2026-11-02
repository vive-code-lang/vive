#include "lifecycle.hpp"

static constexpr btree_bench::Trace traces[] = {
    {"interleaved-union", 0, UINT64_C(456), UINT64_C(6371746858535232441), UINT64_C(6541569987725611849)},
    {"small-right-intersection", 1, UINT64_C(456), UINT64_C(276852188), UINT64_C(357330725582442554)},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    btree_bench::Word result = UINT64_MAX;
    require(!reinterpret_cast<btree_bench::Run>(symbol)(16, 2, &result) && result == UINT64_MAX,
            "unsupported algebra mode published a digest");
    return btree_bench::exercise(symbol, settings, traces, false);
}
