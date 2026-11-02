#include "range_workload.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return ranges::exercise(symbol,settings,false);
}
