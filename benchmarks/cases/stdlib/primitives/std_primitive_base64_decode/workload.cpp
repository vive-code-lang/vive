#include "base64_workload.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return b64::exercise(symbol,settings,false);
}
