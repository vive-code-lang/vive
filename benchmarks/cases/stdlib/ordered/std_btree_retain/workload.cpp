#include "lifecycle.hpp"

static constexpr btree_bench::Trace traces[] = {
    {"map-retain-all", 0, UINT64_C(0), UINT64_C(13306183544289462272), UINT64_C(10998439043358090752)},
    {"set-retain-half", 1, UINT64_C(0), UINT64_C(1294910951890020480), UINT64_C(11600989559209541632)},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return btree_bench::exercise(symbol, settings, traces, false);
}
