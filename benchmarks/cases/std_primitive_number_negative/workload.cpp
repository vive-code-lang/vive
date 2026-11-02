#include "number_workload.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return numbers::exercise(symbol, settings);
}
