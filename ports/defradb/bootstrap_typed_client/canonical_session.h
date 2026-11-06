/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_DEFRADB_CANONICAL_SESSION_H
#define VIVE_DEFRADB_CANONICAL_SESSION_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

struct canonical_session;
struct canonical_session *canonical_session_open(const char *path);
bool canonical_session_apply(struct canonical_session *, const uint8_t *request, size_t length,
                             uint8_t *reply, size_t capacity, size_t *written);
bool canonical_session_close(struct canonical_session **session);
#endif
