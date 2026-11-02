#include "idct_workload.hpp"
bench::Sample bench::exercise(void *fn, const Settings &s) { return idct_bench::exercise(fn, s, false); }
