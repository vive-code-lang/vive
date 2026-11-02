#include <stdbool.h>
#include <stdint.h>

// Allocation probes in the historical replay use this same phase boundary.
bool policy_churn_marker(uint64_t phase) { (void)phase; return true; }
