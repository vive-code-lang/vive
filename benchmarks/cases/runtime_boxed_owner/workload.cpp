#include "boxed_workload.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return boxed_roundtrip(symbol, settings);
}
