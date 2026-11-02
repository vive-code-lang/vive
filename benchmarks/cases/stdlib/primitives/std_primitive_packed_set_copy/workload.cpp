#include "lookup_workload.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return packed::exercise_lookup(symbol, settings, false);
}
