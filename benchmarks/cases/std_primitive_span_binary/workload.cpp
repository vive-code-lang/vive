// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "search_workload.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return search(symbol,settings,Search::binary);
}
