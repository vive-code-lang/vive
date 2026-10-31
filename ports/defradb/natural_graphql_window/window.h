// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_NATURAL_GRAPHQL_WINDOW_H
#define VIVE_NATURAL_GRAPHQL_WINDOW_H

#include <stdbool.h>
#include <stdint.h>

enum { VIVE_WINDOW_STOP, VIVE_WINDOW_SKIP, VIVE_WINDOW_EMIT };

// Call before polling the merged collection stream. The consumed count starts
// at zero and advances for each real row, including skipped rows. Zero limit
// means unbounded. The checked request parser supplies uint64 argument values.
bool vive_graphql_collection_window(uint64_t limit, uint64_t offset,
                                    uint64_t consumed, uint64_t *action);

#endif
