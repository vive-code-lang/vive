// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_DEFRADB_GRAPHQL_POINT_REQUEST_H
#define VIVE_DEFRADB_GRAPHQL_POINT_REQUEST_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum {
    VIVE_POINT_REQUEST_JSON_MAX = 4096,
    VIVE_POINT_REQUEST_WORK_MAX = VIVE_POINT_REQUEST_JSON_MAX,
    VIVE_POINT_REQUEST_PLAN_MAX = 4 * VIVE_POINT_REQUEST_JSON_MAX + 160
};

enum vive_point_request_status {
    VIVE_POINT_REQUEST_READY = 0,
    VIVE_POINT_REQUEST_UNSUPPORTED = 1,
    VIVE_POINT_REQUEST_BAD_ENVELOPE = 2
};

enum vive_point_root_flags {
    VIVE_POINT_ROOT_SCAN = 8,
    VIVE_POINT_ROOT_WINDOW = 128,
    VIVE_POINT_ROOT_EMPTY_ID = 1,
    VIVE_POINT_ROOT_SHOW_DELETED = 2
};

// For a smaller request, work_cap >= json_len and plan_cap >= 4 * json_len + 160.
// The plan holds flags, a 40-byte document ID, length-prefixed root names,
// an optional offset and limit with their diagnostics, and field pairs in response-name order.
bool vive_graphql_point_request(const uint8_t *json, size_t json_len,
                                uint8_t *work, size_t work_cap,
                                uint8_t *plan, size_t plan_cap,
                                uint64_t *written, uint64_t *status);

#endif
