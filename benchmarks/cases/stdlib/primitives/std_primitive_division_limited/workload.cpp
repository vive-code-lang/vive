#include "quotient_workload.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return quotients::exercise(symbol,settings,quotients::Root::limited);
}
